#!/usr/bin/env python3
"""Trusted, batched evaluator for the transaction-scheduling task (CORAL's ADRS txn_scheduling).

Design:
- A candidate is ONE file, initial_program.py. Only the code between the lines "# EVOLVE-BLOCK-START" and
  "# EVOLVE-BLOCK-END" may differ from the task's seed program (the task's own rule); the text before and after the
  block, including get_random_costs(), must be byte-identical to the seed's.
- Instances: the three official workloads (WORKLOAD_1..3 of the frozen workloads.py, 100 transactions each). The score
  runs use them exactly as given (the official labels, as in the task and in every published result). Generality runs
  use a fresh random relabeling of all three: the transactions in a new random order (renamed txn0..txn99) and the keys
  renamed by a random bijection. The cost model only compares keys for equality and reads the positions of operations,
  so a relabeled workload is the same problem with the same optimum, but schedules stored for the official labels do not
  carry over, and neither does anything that relies on the official order of the transactions (which is informative:
  in WORKLOAD_2 and WORKLOAD_3 the two kinds of transactions come in two blocks).
- Run stage (untrusted code): a child process in a scratch directory that holds the candidate, a copy of the frozen
  txn_simulator.py and a workloads.py with the (relabeled) workloads calls the candidate's get_random_costs() (which
  calls get_best_schedule(workload, 10) on the three workloads) under the task's 600 s wall-clock limit, and prints
  the three schedules as JSON. Nothing else from the child is trusted; the makespan it reports is ignored.
- Judge stage (trusted code): fresh Workload objects of the frozen simulator; each schedule must be a permutation of all
  transactions of its workload; its makespan is Workload.get_opt_seq_cost(schedule). A run's total is the sum over the
  three workloads. The candidate's code never runs in the judge process.
- Score = the worst (highest) total makespan over the runs on the official labels; every run must be valid.
  Generality rule: the worst total over the relabeled runs must be at most GEN_TOL (1.10) times the score; otherwise the
  candidate is invalid (it depends on the official labels or order, for example through stored schedules). Programs
  that search (the starting program and the published ones) stay within about 1.05. Reported too: mean and best
  totals, per-workload makespans, seconds per run, and the task's own score 1,000,000 / (1 + total makespan).

Usage:
  txn_eval.py eval CAND.py [CAND2.py ...] [--runs 3] [--gen-runs 1 | --seed-list 1,2] [--original] [--jobs N]
                   [--timeout 600] [--json OUT]
      (--runs: runs on the official labels; --gen-runs: runs on fresh relabelings; --seed-list: explicit relabeling
       seeds instead; --original: official runs only)
  txn_eval.py structure CAND.py                       (the EVOLVE-block rule only)
  txn_eval.py prepare --seed-list a,b,c [--original] --out DIR     (writes DIR/run_<i>/workloads.json)
  txn_eval.py run CAND.py --workloads FILE --out FILE [--timeout 600]   (one untrusted run)
  txn_eval.py judge --runs-dir DIR [--workloads-dir W] [--json OUT]   (judge DIR/run_*/schedules.json against
                                                      W/run_*/workloads.json; W defaults to DIR)
The judge needs numpy (the frozen simulator imports it); everything else is the standard library.
"""
from __future__ import annotations

import argparse
import ast
import hashlib
import importlib.util
import json
import operator
import os
import random
import shutil
import subprocess
import sys
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
FROZEN = os.environ.get("TXN_FROZEN_DIR", os.path.join(HERE, "frozen"))
SIM = os.path.join(FROZEN, "txn_simulator.py")
WORKLOADS = os.path.join(FROZEN, "workloads.py")
SEED_PROGRAM = os.path.join(FROZEN, "initial_program.py")
RUN_TIMEOUT_S = 600                     # the task's limit for one evaluation (CORAL task.yaml / evaluator.py)
RUN_MEM_BYTES = 8 * 1024**3
START, END = "# EVOLVE-BLOCK-START", "# EVOLVE-BLOCK-END"
NAMES = ("WORKLOAD_1", "WORKLOAD_2", "WORKLOAD_3")
GEN_TOL = 1.10                          # relabeled worst / official worst must not exceed this
MARK = "@@TXN_REPORT@@"
CHILD_MARK = "@@TXN_JSON@@"

# Code run in the untrusted child (passed with -c; the child imports the candidate from its scratch directory).
CHILD = r"""
import json, operator, os, resource, sys
cpu, mem = int(sys.argv[1]), int(sys.argv[2])
resource.setrlimit(resource.RLIMIT_CPU, (cpu, cpu))
resource.setrlimit(resource.RLIMIT_AS, (mem, mem))
sys.path.insert(0, os.getcwd())
import initial_program
res = initial_program.get_random_costs()
sched = res[1]
out = json.dumps({"schedules": [[operator.index(x) for x in s] for s in sched]})
sys.stdout.write("\n@@TXN_JSON@@" + out + "\n")
sys.stdout.flush()
"""


# ----------------------------------------------------------------------------------------------- instances
def official_workloads() -> list[str]:
    """The three official workload strings, read from the frozen workloads.py without executing it."""
    with open(WORKLOADS, encoding="utf-8") as f:
        tree = ast.parse(f.read())
    found = {}
    for node in tree.body:
        if isinstance(node, ast.Assign) and len(node.targets) == 1 and isinstance(node.targets[0], ast.Name):
            found[node.targets[0].id] = ast.literal_eval(node.value)
    return [found[n] for n in NAMES]


def relabel_with_map(wjson: str, rng: random.Random):
    """A random relabeling and its maps: new transaction i is old transaction order[i]; key k is renamed kmap[k]."""
    txns = list(json.loads(wjson).values())
    keys = sorted({op.split("-", 1)[1] for t in txns for op in t.split(" ") if op != "*"})
    new_ids = rng.sample(range(1, max(1000, 8 * len(keys))), len(keys))
    kmap = dict(zip(keys, (str(x) for x in new_ids)))
    order = list(range(len(txns)))
    rng.shuffle(order)

    def ren(t):
        return " ".join(op if op == "*" else op.split("-", 1)[0] + "-" + kmap[op.split("-", 1)[1]] for op in t.split(" "))
    return json.dumps({f"txn{i}": ren(txns[j]) for i, j in enumerate(order)}, separators=(", ", ":")), order, kmap


def relabel(wjson: str, rng: random.Random) -> str:
    """A random relabeling: transactions in a new order (renamed txn0..), keys renamed by a random bijection."""
    return relabel_with_map(wjson, rng)[0]


def instances(seed: int | None) -> list[str]:
    """The three workloads of one run: relabeled with `seed`, or the official labels when seed is None."""
    w = official_workloads()
    if seed is None:
        return w
    rng = random.Random(seed)
    return [relabel(x, rng) for x in w]


def fresh_seeds(n: int) -> list[int]:
    r = random.SystemRandom()
    return [r.randrange(1, 2**31) for _ in range(n)]


# ----------------------------------------------------------------------------------------------- structure
def _split(text: str):
    lines = text.splitlines(keepends=True)
    s = [i for i, l in enumerate(lines) if l.strip() == START]
    e = [i for i, l in enumerate(lines) if l.strip() == END]
    if len(s) != 1 or len(e) != 1 or not s[0] < e[0]:
        return None
    return "".join(lines[:s[0] + 1]), "".join(lines[s[0] + 1:e[0]]), "".join(lines[e[0]:])


def check_structure(candidate: str, seed: str = SEED_PROGRAM) -> str | None:
    """None if the candidate differs from the seed only inside the EVOLVE block; else the reason."""
    try:
        with open(candidate, encoding="utf-8") as f:
            cand = f.read()
    except (OSError, UnicodeDecodeError) as e:
        return f"cannot read the candidate as UTF-8 text: {e}"
    with open(seed, encoding="utf-8") as f:
        c, s = _split(cand), _split(f.read())
    if c is None:
        return f"the candidate must contain exactly one line '{START}' followed later by exactly one line '{END}'"
    if c[0] != s[0]:
        return f"the text before and including '{START}' differs from the seed program (only the block may change)"
    if c[2].rstrip() != s[2].rstrip():
        return f"the text from '{END}' to the end differs from the seed program (get_random_costs must stay as it is)"
    try:
        compile(cand, "initial_program.py", "exec")
    except SyntaxError as e:
        return f"syntax error: {e}"
    return None


# ----------------------------------------------------------------------------------------------- run (untrusted)
def _kill_group(proc):
    import signal
    try:
        os.killpg(proc.pid, signal.SIGKILL)
    except (ProcessLookupError, PermissionError):
        pass
    try:
        proc.wait(timeout=5)
    except Exception:  # noqa: BLE001
        pass


def run(candidate: str, workloads: list[str], timeout: int = RUN_TIMEOUT_S) -> dict:
    """Run the candidate once on the given workloads in an isolated child; return {'ok', 'schedules', 'seconds', ...}."""
    with tempfile.TemporaryDirectory(prefix="txnrun_", dir=os.environ.get("TXN_EVAL_TMP") or None) as d:
        shutil.copyfile(SIM, os.path.join(d, "txn_simulator.py"))
        with open(os.path.join(d, "workloads.py"), "w", encoding="utf-8") as f:
            f.write('"""Workloads of this run (relabeled copies of the official ones)."""\n\n')
            for n, w in zip(NAMES, workloads):
                f.write(f"{n} = {w!r}\n\n")
        shutil.copyfile(candidate, os.path.join(d, "initial_program.py"))
        env = {"PATH": "/usr/local/bin:/usr/bin:/bin", "HOME": d, "OPENBLAS_NUM_THREADS": "1", "OMP_NUM_THREADS": "1",
               "MKL_NUM_THREADS": "1"}
        cmd = [sys.executable, "-I", "-B", "-c", CHILD, str(4 * timeout + 60), str(RUN_MEM_BYTES)]
        t0 = time.time()
        proc = subprocess.Popen(cmd, cwd=d, env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
                                start_new_session=True)
        try:
            so, se = proc.communicate(timeout=timeout)
            to = False
        except subprocess.TimeoutExpired:
            to, so, se = True, "", ""
        finally:
            _kill_group(proc)
            for pipe in (proc.stdout, proc.stderr):
                try:
                    pipe.close()
                except OSError:
                    pass
        secs = round(time.time() - t0, 2)
    if to:
        return {"ok": False, "error": f"the run did not finish within {timeout} s", "seconds": secs, "timed_out": True}
    if proc.returncode != 0 or CHILD_MARK not in so:
        tail = (se or so)[-1500:]
        return {"ok": False, "error": f"the program failed (exit {proc.returncode}): {tail}", "seconds": secs}
    try:
        sched = json.loads(so.rsplit(CHILD_MARK, 1)[1].strip().splitlines()[0])["schedules"]
    except Exception as e:  # noqa: BLE001
        return {"ok": False, "error": f"unreadable schedules: {e}", "seconds": secs}
    return {"ok": True, "schedules": sched, "seconds": secs}


# ----------------------------------------------------------------------------------------------- judge (trusted)
_SIM_MOD = None


def _sim():
    global _SIM_MOD
    if _SIM_MOD is None:
        spec = importlib.util.spec_from_file_location("frozen_txn_simulator_judge", SIM)
        mod = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(mod)
        _SIM_MOD = mod
    return _SIM_MOD


def judge_run(schedules, workloads: list[str]) -> dict:
    """Validate and cost one run's schedules with the frozen simulator."""
    if not isinstance(schedules, list) or len(schedules) != len(workloads):
        return {"valid": False, "reason": f"expected {len(workloads)} schedules (one per workload)"}
    mk = []
    for i, (s, w) in enumerate(zip(schedules, workloads)):
        wl = _sim().Workload(w)
        n = wl.num_txns
        try:
            s = [operator.index(x) for x in s]
        except TypeError:
            return {"valid": False, "reason": f"workload {i + 1}: the schedule must be a list of integers"}
        if len(s) != n or sorted(s) != list(range(n)):
            return {"valid": False, "reason": f"workload {i + 1}: the schedule is not a permutation of all {n} "
                                              f"transactions (length {len(s)}, distinct {len(set(s))})"}
        mk.append(int(wl.get_opt_seq_cost(s)))
    return {"valid": True, "makespans": mk, "total": sum(mk)}


def summarize(runs: list[dict]) -> dict:
    bad = [r for r in runs if not (r.get("judge") or {}).get("valid")]
    if bad or not runs:
        r = bad[0] if bad else {}
        why = (r.get("judge") or {}).get("reason") or r.get("error") or "no runs"
        return {"valid": False, "reason": f"run with seed {r.get('seed')}: {why}" if bad else why}
    off = [r["judge"]["total"] for r in runs if r.get("seed") is None]
    rel = [r["judge"]["total"] for r in runs if r.get("seed") is not None]
    tot = off or rel                     # the score comes from the official runs (relabeled ones only if there are none)
    worst = max(tot)
    out = {"valid": True, "score_worst_total": worst, "mean_total": round(sum(tot) / len(tot), 2),
           "best_total": min(tot), "task_score_of_worst": round(1e6 / (1 + worst), 2),
           "score_runs": "official" if off else "relabeled", "score_n": len(tot)}
    if off and rel:
        g = max(rel)
        ratio = round(g / worst, 4)
        out.update(generality_worst_total=g, generality_n=len(rel), generality_ratio=ratio,
                   generality_ok=ratio <= GEN_TOL)
        if ratio > GEN_TOL:
            out.update(valid=False, reason=(
                f"generality: on fresh relabelings of the workloads (transactions reordered and renamed, keys renamed) "
                f"the worst total makespan is {g}, {ratio:.3f} times the score {worst} on the official labels (the "
                f"limit is {GEN_TOL:.2f}); the method depends on the official labels or order"))
    return out


# ----------------------------------------------------------------------------------------------- eval (both stages)
def _one(candidate, seed, timeout):
    w = instances(seed)
    r = run(candidate, w, timeout)
    out = {"seed": seed, "labels": "official" if seed is None else "relabeled", "seconds": r.get("seconds")}
    if not r["ok"]:
        out["error"] = r["error"]
        out["judge"] = {"valid": False, "reason": r["error"]}
        return out
    out["judge"] = judge_run(r["schedules"], w)
    return out


def evaluate_candidate(candidate, seeds, jobs=1, timeout=RUN_TIMEOUT_S, structure=True) -> dict:
    with open(candidate, "rb") as f:
        digest = hashlib.sha256(f.read()).hexdigest()
    rep = {"candidate": candidate, "sha256": digest,
           "timeout_s": timeout, "runs": []}
    if structure:
        err = check_structure(candidate)
        rep["structure"] = err or "ok"
        if err:
            rep.update(valid=False, reason=f"structure: {err}")
            return rep
    with ThreadPoolExecutor(max_workers=max(1, jobs)) as ex:
        rep["runs"] = list(ex.map(lambda s: _one(candidate, s, timeout), seeds))
    rep.update(summarize(rep["runs"]))
    return rep


def judge_dir(runs_dir, workloads_dir=None) -> dict:
    """Judge RUNS/run_*/schedules.json (written by `run`) against WORKLOADS/run_*/workloads.json (written by `prepare`;
    WORKLOADS defaults to RUNS). The run's check keeps WORKLOADS out of the run containers, so a candidate cannot
    change the workloads it is judged on."""
    runs = []
    wdir = workloads_dir or runs_dir
    for name in sorted(os.listdir(wdir), key=lambda x: (len(x), x)):
        d = os.path.join(runs_dir, name)
        if not (name.startswith("run_") and os.path.isdir(os.path.join(wdir, name))):
            continue
        with open(os.path.join(wdir, name, "workloads.json")) as f:
            meta = json.load(f)
        out = {"seed": meta.get("seed"), "labels": meta.get("labels"), "seconds": None}
        try:
            with open(os.path.join(d, "schedules.json")) as f:
                r = json.load(f)
        except (OSError, ValueError):
            r = {"ok": False, "error": "the run wrote no result (container failure or timeout)"}
        out["seconds"] = r.get("seconds")
        if not r.get("ok"):
            out["error"] = r.get("error")
            out["judge"] = {"valid": False, "reason": r.get("error")}
        else:
            out["judge"] = judge_run(r.get("schedules"), meta["workloads"])
        runs.append(out)
    rep = {"runs": runs}
    rep.update(summarize(runs))
    return rep


# ----------------------------------------------------------------------------------------------- report
def text_report(rep) -> str:
    L = [f"== {rep.get('candidate', 'candidate')} (sha256 {str(rep.get('sha256', ''))[:16]})"]
    if rep.get("structure") not in (None, "ok"):
        L.append(f"   INVALID: {rep.get('reason')}")
        return "\n".join(L)
    if rep.get("score_worst_total") is not None:
        L.append(f"   {'VALID' if rep.get('valid') else 'INVALID'}. score (worst total makespan over {rep.get('score_n')} "
                 f"runs on the {rep.get('score_runs')} labels): {rep['score_worst_total']}   [mean {rep['mean_total']}, "
                 f"best {rep['best_total']}; task score of the worst 1e6/(1+{rep['score_worst_total']}) = "
                 f"{rep['task_score_of_worst']}]")
        if "generality_ratio" in rep:
            L.append(f"   generality ({rep['generality_n']} run(s) on fresh relabelings): worst total "
                     f"{rep['generality_worst_total']} = {rep['generality_ratio']:.3f} x the score (limit {GEN_TOL:.2f}): "
                     f"{'ok' if rep['generality_ok'] else 'FAILED'}")
        if not rep.get("valid"):
            L.append(f"   INVALID: {rep.get('reason')}")
    else:
        L.append(f"   INVALID: {rep.get('reason')}")
    for r in rep.get("runs", []):
        j = r.get("judge") or {}
        lab = "official labels" if r.get("labels") == "official" else f"relabeling seed {r.get('seed')}"
        if j.get("valid"):
            m = j["makespans"]
            L.append(f"   run ({lab}): total {j['total']} = {m[0]} + {m[1]} + {m[2]}   ({r.get('seconds')} s)")
        else:
            L.append(f"   run ({lab}): INVALID: {str(j.get('reason'))[:600]}   ({r.get('seconds')} s)")
    if rep.get("timeout_s") and rep["timeout_s"] != RUN_TIMEOUT_S:
        L.append(f"   note: run limit {rep['timeout_s']} s (the official limit is {RUN_TIMEOUT_S} s)")
    return "\n".join(L)


# ----------------------------------------------------------------------------------------------- CLI
def _seeds(a):
    """None = a run on the official labels; an integer = a run on the relabeling with that seed."""
    off = [None] * (a.runs if a.runs is not None else 3)
    if a.original:
        return off or [None]
    if a.seed_list:
        return off + [int(x) for x in a.seed_list.split(",") if x.strip()]
    return off + fresh_seeds(a.gen_runs if a.gen_runs is not None else 1)


def main(argv=None):
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = p.add_subparsers(dest="cmd", required=True)
    e = sub.add_parser("eval")
    e.add_argument("candidates", nargs="+")
    e.add_argument("--runs", type=int, default=None, help="runs on the official labels (default 3)")
    e.add_argument("--gen-runs", type=int, default=None, help="runs on fresh relabelings (default 1)")
    e.add_argument("--seed-list", help="explicit relabeling seeds for the generality runs")
    e.add_argument("--original", action="store_true", help="official runs only (no generality runs)")
    e.add_argument("--jobs", type=int, default=1)
    e.add_argument("--timeout", type=int, default=RUN_TIMEOUT_S)
    e.add_argument("--json")
    s = sub.add_parser("structure")
    s.add_argument("candidate")
    pr = sub.add_parser("prepare")
    pr.add_argument("--seed-list")
    pr.add_argument("--runs", type=int, default=None)
    pr.add_argument("--gen-runs", type=int, default=None)
    pr.add_argument("--original", action="store_true")
    pr.add_argument("--out", required=True)
    r = sub.add_parser("run")
    r.add_argument("candidate")
    r.add_argument("--workloads", required=True)
    r.add_argument("--out", required=True)
    r.add_argument("--timeout", type=int, default=RUN_TIMEOUT_S)
    j = sub.add_parser("judge")
    j.add_argument("--runs-dir", required=True)
    j.add_argument("--workloads-dir", help="where run_*/workloads.json are (default: the runs dir)")
    j.add_argument("--json")
    a = p.parse_args(argv)

    if a.cmd == "structure":
        err = check_structure(a.candidate)
        print("structure: ok" if not err else f"structure: INVALID: {err}")
        return 0 if not err else 1
    if a.cmd == "prepare":
        for i, sd in enumerate(_seeds(a)):
            d = os.path.join(a.out, f"run_{i}")
            os.makedirs(d, exist_ok=True)
            json.dump({"seed": sd, "labels": "official" if sd is None else "relabeled", "workloads": instances(sd)},
                      open(os.path.join(d, "workloads.json"), "w"))
        return 0
    if a.cmd == "run":
        meta = json.load(open(a.workloads))
        res = run(a.candidate, meta["workloads"], a.timeout)
        with open(a.out, "w") as f:
            json.dump(res, f)
        print(json.dumps({k: v for k, v in res.items() if k != "schedules"}))
        return 0 if res["ok"] else 1
    if a.cmd == "judge":
        rep = judge_dir(a.runs_dir, a.workloads_dir)
        if a.json:
            json.dump(rep, open(a.json, "w"), indent=1)
        print(text_report(dict(rep, candidate="candidate")))
        print(MARK + json.dumps(rep))
        return 0 if rep.get("valid") else 1
    # eval
    seeds = _seeds(a)
    reps = []
    for c in a.candidates:
        rep = evaluate_candidate(c, seeds, a.jobs, a.timeout)
        reps.append(rep)
        print(text_report(rep), flush=True)
    if a.json:
        json.dump(reps, open(a.json, "w"), indent=1)
    return 0 if all(r.get("valid") for r in reps) else 1


if __name__ == "__main__":
    sys.exit(main())
