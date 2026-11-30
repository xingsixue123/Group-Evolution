"""Final judging of the transaction-scheduling task (operator only, after the run and after final_submission.py).

usage: python3 -I scripts/final_judge.py <run number> [--runs 10]   (GEVO_SMOKE=1: a smoke run under smoke/runs/)

Input: runs/r<N>/final/summary.json from final_submission.py (the pool's best merged candidate; final/app holds the
image's /app with the candidate's initial_program.py over it). Steps:
1. Re-judge the candidate with the trusted evaluator (solver_gate.selftest: one fresh offline container per run, one
   core, the task's 600 s limit; schedules judged with the frozen simulator in a separate container): N runs on the
   official workloads (the score: their worst total makespan; mean and best too; the task's score 1e6/(1+makespan))
   and N runs on NEW random relabelings (the generality rule: their worst must be at most 1.10 times the score).
2. The official evaluator: CORAL's own taskdata/evaluator.py (benchmarks/CORAL @ 0123dfb, examples/ADRS/txn_scheduling)
   run once on a fresh copy of the frozen task directory with the candidate as initial_program.py, in a fresh offline
   container (its makespan is the one the program reports; step 1 recomputes every makespan itself).
3. The EVOLVE-block rule against the frozen starting program; the evaluator's frozen copies equal the benchmark's
   files, whose hashes must match tools/benchmarks.lock.json; `tools/benchmark_freeze.py verify`.
Writes runs/r<N>/final/judge.json and prints a summary.
"""
import hashlib, importlib.util, json, os, re, shutil, subprocess, sys, tempfile
from datetime import datetime

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import C, CFG  # noqa: E402
import solver_gate  # noqa: E402

SF = os.path.abspath(os.path.join(C, "..", "..", ".."))
NAME = "CORAL"
TASK_REL = "examples/ADRS/txn_scheduling"
TASK = os.path.join(SF, "benchmarks", NAME, TASK_REL)


def sha(p):
    return hashlib.sha256(open(p, "rb").read()).hexdigest()


def rejudge(cand_file, seeds, tag):
    work = tempfile.mkdtemp(prefix="tfinal-", dir=os.path.join(C, "..", ".."))
    try:
        app = os.path.join(work, "ws", "Pool", "PFINAL", "app")
        os.makedirs(app)
        shutil.copy2(cand_file, os.path.join(app, "initial_program.py"))
        res = solver_gate.selftest(os.path.join(work, "ws"), "PFINAL",
                                   f"{CFG['tag']}-selftest-final-{tag}-{os.urandom(3).hex()}", seeds=seeds)
    finally:
        subprocess.run(["chmod", "-R", "u+w", work], capture_output=True)
        shutil.rmtree(work, ignore_errors=True)
    rep = res.get("report") or {}
    return {"seeds": seeds, "status": res.get("status"), "why": res.get("why"), "score": res.get("score"),
            "runs": [{"seed": r.get("seed"), "makespans": (r.get("judge") or {}).get("makespans"),
                      "total": (r.get("judge") or {}).get("total"), "seconds": r.get("seconds"),
                      "valid": (r.get("judge") or {}).get("valid"), "reason": (r.get("judge") or {}).get("reason")}
                     for r in rep.get("runs") or []]}


def official(cand_file):
    work = tempfile.mkdtemp(prefix="tofficial-", dir=os.path.join(C, "..", ".."))
    try:
        cp = os.path.join(work, "task")
        shutil.copytree(TASK, cp)
        subprocess.run(["chmod", "-R", "u+w", cp], check=True)
        shutil.copy2(cand_file, os.path.join(cp, "taskdata", "initial_program.py"))
        code = ("import json, sys; sys.path.insert(0, '/w/taskdata'); import evaluator; "
                "r = evaluator.evaluate('/w/taskdata/initial_program.py'); print('@@OFFICIAL@@' + json.dumps(r))")
        name = f"{CFG['tag']}-final-official-{os.urandom(3).hex()}"
        argv = ["docker", "run", "--rm", "--name", name, "--network", "none", "--user", f"{os.getuid()}:{os.getgid()}",
                "--cpus", "1", "--memory", "4g", "-e", "PYTHONDONTWRITEBYTECODE=1", "-v", f"{cp}:/w:rw", "-w", "/w",
                "--entrypoint", "python3", CFG["image"], "-c", code]
        p = subprocess.run(argv, capture_output=True, text=True, timeout=900)
        out = p.stdout + p.stderr
    finally:
        subprocess.run(["chmod", "-R", "u+w", work], capture_output=True)
        shutil.rmtree(work, ignore_errors=True)
    r = None
    if "@@OFFICIAL@@" in out:
        try:
            r = json.loads(out.rsplit("@@OFFICIAL@@", 1)[1].strip().splitlines()[0])
        except (ValueError, IndexError):
            r = None
    return {"result": r, "output_tail": out[-3000:]}


def frozen_checks(cand_file):
    spec = importlib.util.spec_from_file_location("txn_eval_final", os.path.join(C, "txn_eval", "txn_eval.py"))
    te = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(te)
    fz = os.path.join(C, "txn_eval", "frozen")
    pairs = {"txn_simulator.py": "taskdata/txn_simulator.py", "workloads.py": "taskdata/workloads.py",
             "initial_program.py": "seed/initial_program.py"}
    same = {f: sha(os.path.join(fz, f)) == sha(os.path.join(TASK, rel)) for f, rel in pairs.items()}
    lock = json.load(open(os.path.join(SF, "tools", "benchmarks.lock.json")))
    entry = lock.get(NAME) or (lock.get("benchmarks") or {}).get(NAME) or {}
    files = entry.get("files") or entry.get("manifest") or {}
    lock_ok = all(files.get(f"{TASK_REL}/{rel}") == sha(os.path.join(TASK, rel)) for rel in pairs.values()) \
        if files else None
    return {"evolve_block_rule": te.check_structure(cand_file) or "ok", "frozen_copies_equal_benchmark": same,
            "benchmark_files_match_lock": lock_ok}


def summary(r):
    s = r.get("score") or {}
    return (f"{r['status']}{(' (' + str(r.get('why')) + ')') if r.get('why') else ''}: worst {s.get('value')} mean "
            f"{s.get('mean')} best {s.get('best')} (task score {s.get('task_score')}); generality ratio "
            f"{s.get('generality_ratio')}")


def main(argv):
    if not argv:
        print(__doc__)
        return 2
    n = 10
    if "--runs" in argv:
        n = int(argv[argv.index("--runs") + 1])
    rd = os.path.join(C, "smoke" if os.environ.get("GEVO_SMOKE") else "", "runs", f"r{argv[0]}")
    summ = json.load(open(os.path.join(rd, "final", "summary.json")))
    best = summ.get("best")
    if not best:
        print("no final candidate in final/summary.json")
        return 1
    cand = os.path.join(best["app"], "initial_program.py")
    import random
    seeds = [random.SystemRandom().randrange(1, 2**31) for _ in range(n)]
    out = {"t": datetime.now().isoformat(timespec="seconds"), "candidate": best["pr"], "rev": best.get("rev"),
           "run_score": best.get("score"), "candidate_sha256": sha(cand)}
    out["frozen"] = frozen_checks(cand)
    out["rejudge"] = rejudge(cand, [None] * n + seeds, "final")
    out["official_evaluator"] = official(cand)
    v = subprocess.run([sys.executable, "-I", os.path.join(SF, "tools", "benchmark_freeze.py"), "verify"],
                       capture_output=True, text=True)
    out["benchmark_freeze_verify"] = {"rc": v.returncode, "out": v.stdout[-2000:]}
    rj, of = out["rejudge"], out["official_evaluator"].get("result") or {}
    out["final_score_worst_total_makespan"] = (rj.get("score") or {}).get("value") if rj["status"] == "ok" else None
    out["valid"] = (rj["status"] == "ok" and out["frozen"]["evolve_block_rule"] == "ok"
                    and all(out["frozen"]["frozen_copies_equal_benchmark"].values()) and v.returncode == 0
                    and of.get("validity") == 1.0)
    with open(os.path.join(rd, "final", "judge.json"), "w") as f:
        json.dump(out, f, indent=1, default=str)
    print(f"candidate {best['pr']} (sha256 {out['candidate_sha256'][:16]}): valid={out['valid']}")
    print(f"  run score {(best.get('score') or {}).get('value')}")
    print(f"  re-judge, {n} runs on the official workloads + {n} on new relabelings: {summary(rj)}")
    print(f"  official CORAL evaluator (one run): makespan {of.get('makespan')}, validity {of.get('validity')}, "
          f"combined_score {of.get('combined_score')}")
    print(f"  EVOLVE-block rule {out['frozen']['evolve_block_rule']}; frozen copies equal benchmark "
          f"{out['frozen']['frozen_copies_equal_benchmark']}; lock {out['frozen']['benchmark_files_match_lock']}; "
          f"benchmark_freeze verify rc {v.returncode}")
    return 0 if out["valid"] else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
