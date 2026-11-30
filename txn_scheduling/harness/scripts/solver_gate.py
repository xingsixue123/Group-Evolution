"""The pool gate of the transaction-scheduling task (CORAL's ADRS txn_scheduling), in the solver track's slot.
gate.run calls run() below when config task.track is "solver" (config task.family is "txn").

A txn PR is the directory Pool/<id>/ of its author's workspace: PR.md (header + description) and, for a `claim`
(a complete candidate), exactly one file, `app/initial_program.py`, the task's program in which only the code between
"# EVOLVE-BLOCK-START" and "# EVOLVE-BLOCK-END" differs from the starting program (the task's own rule). `note` PRs are
Markdown only. Nothing else of the author's workspace is taken.

Scoring uses the trusted evaluator txn_eval (txn_eval/):
1. this process (trusted) writes the workloads of each run into a directory no candidate container ever mounts: the
   three official workloads as given for the score runs (config task.runs, default 3), and fresh random relabelings
   of them (the same problem with the same optimum) for the generality runs (config task.gen_runs, default 1);
2. run containers (one per run, fresh, offline, one core each, the task's 600 s limit): `txn_eval.py run` executes the
   candidate's get_random_costs() in an isolated child and writes the schedules it returns; the container sees its own
   workloads read-only and an empty output directory;
3. a judge container (fresh, offline, no candidate code): `txn_eval.py judge` validates every schedule (a permutation of
   all transactions) and costs it with the frozen simulator, reading the workloads from the trusted directory.
Score = the worst (highest) total makespan over the runs on the official labels; a run that is invalid, crashes or
exceeds 600 s means no score, and so does a generality run worse than 1.10 times the score (txn_eval.GEN_TOL).
The gate (run(), on the gate threads) checks the PR's files and the EVOLVE-block rule; the full check (selftest(), on
the check queue, on cores of its own) runs and judges. Scores and the merge rule are disclosed to agents: a claim merges
only if every run is valid and its score is at most that of the pool's best merged candidate.
Identical resubmissions are refused before checking, as in gate.py.
"""
import hashlib, importlib.util, json, os, re, shutil, subprocess, tempfile, threading, time

from common import C, CFG
import cpulayout
import sandbox
import solver_score

PR_TYPES = ("claim", "note")
HEADER_KEYS = ["type", "title", "tags", "depends", "revises", "rescues", "challenges"]
CAND = "app/initial_program.py"
EVAL = "/opt/txn_eval/txn_eval.py"
MARK = "@@TXN_REPORT@@"
TXN_EVAL_PY = os.path.join(C, "txn_eval", "txn_eval.py")


def _txn_eval():
    """The trusted evaluator's module (standard library only for what the gate uses: the EVOLVE-block rule and the
    relabeled workloads; the simulator, which needs numpy, runs only in the judge container)."""
    spec = importlib.util.spec_from_file_location("txn_eval_gate", TXN_EVAL_PY)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def V(code, msg):
    return {"code": code, "msg": msg}


CHECK_CLASS = {"path": "trust", "symlink": "trust", "file_type": "trust", "header": "quality", "structure": "quality",
               "size": "quality", "build": "quality", "selftest": "quality", "timeout": "quality", "link": "quality"}


def failure_class(violations):
    codes = {v["code"] for v in violations}
    if not codes or all(CHECK_CLASS.get(c) == "quality" for c in codes):
        return "near_miss"
    return "trust"


def gate_version():
    h = hashlib.sha256()
    for p in (__file__, os.path.join(C, "scripts", "final_submission.py"), os.path.join(C, "scripts", "solver_score.py"),
              os.path.join(C, "scripts", "cpulayout.py"), TXN_EVAL_PY,
              os.path.join(C, "txn_eval", "frozen", "txn_simulator.py"), os.path.join(C, "txn_eval", "frozen", "workloads.py"),
              os.path.join(C, "txn_eval", "frozen", "initial_program.py")):
        if os.path.exists(p):
            h.update(open(p, "rb").read())
    h.update(json.dumps([CFG["gate"], CFG["image"], CFG["task"], CFG.get("cpusets")], sort_keys=True).encode())
    return h.hexdigest()[:16]


def parse_pr_md(text):
    lines = text.splitlines()
    head, i = {}, 0
    while i < len(lines) and lines[i].strip():
        m = re.match(r"^\s*([A-Za-z_]+)\s*:\s*(.*)$", lines[i])
        if m and m.group(1).lower() in HEADER_KEYS:
            head[m.group(1).lower()] = m.group(2).strip()
        i += 1
    for k in ("tags", "depends", "challenges"):
        head[k] = [x for x in re.split(r"[\s,]+", head.get(k, "")) if x]
    return head, "\n".join(lines[i:]).strip()


def pr_files(pr_dir):
    out = []
    for root, dirs, fs in os.walk(pr_dir, followlinks=False):
        dirs[:] = [d for d in dirs if d not in ("__pycache__",)]
        for f in fs + [d for d in dirs if os.path.islink(os.path.join(root, d))]:
            out.append(os.path.relpath(os.path.join(root, f), pr_dir))
    return sorted(out)


def content_hash(pr_dir, pr_id):
    h = hashlib.sha256()
    for rel in pr_files(pr_dir):
        p = os.path.join(pr_dir, rel)
        if os.path.islink(p):
            continue
        data = open(p, "rb").read().replace(pr_id.encode(), b"P####")
        h.update(rel.encode() + b"\0" + data + b"\0")
    return h.hexdigest()


def is_text(p):
    try:
        data = open(p, "rb").read(65536)
    except OSError:
        return False
    return b"\0" not in data


def check_structure(pr_id, pr_dir):
    v, info = [], {"files": pr_files(pr_dir), "modules": [], "claims": []}
    pm = os.path.join(pr_dir, "PR.md")
    if not os.path.exists(pm):
        return [V("structure", "PR.md is missing")], info
    head, body = parse_pr_md(open(pm, errors="replace").read())
    info["head"], info["type"] = head, head.get("type")
    typ = head.get("type")
    if typ not in PR_TYPES:
        v.append(V("header", f"PR.md: `type:` must be one of {', '.join(PR_TYPES)} (got {typ!r})"))
    if not head.get("title"):
        v.append(V("header", "PR.md: `title:` is missing"))
    if not head.get("tags") or len(head["tags"]) > 6:
        v.append(V("header", "PR.md: `tags:` needs 1 to 6 short words naming the direction of the work"))
    if len(body) < 40:
        v.append(V("header", "PR.md: the description (after the header and a blank line) is missing or too short"))
    if re.search(r"\bA\d{2}\b", head.get("title", "")) or re.search(r"(?i)\b(agent|author)\s+A\d{2}\b", body):
        v.append(V("header", "PR.md: do not name agents (A01, A02, ...); reviews are anonymous"))
    g = CFG["gate"]
    for rel in info["files"]:
        p = os.path.join(pr_dir, rel)
        if os.path.islink(p):
            v.append(V("symlink", f"{rel}: symbolic links are not allowed"))
            continue
        if rel.startswith("..") or "/../" in rel:
            v.append(V("path", f"{rel}: path outside the PR"))
            continue
        if rel == "PR.md":
            continue
        if typ == "note":
            v.append(V("structure", f"{rel}: a note PR contains PR.md only"))
            continue
        if rel != CAND:
            v.append(V("structure", f"{rel}: a claim contains PR.md and {CAND} only (txn_simulator.py and workloads.py "
                                    "are the task's and never part of a candidate)"))
            continue
        size = os.path.getsize(p)
        if size > g.get("max_file_bytes", 2000000):
            v.append(V("size", f"{rel}: {size} bytes (limit {g.get('max_file_bytes', 2000000)})"))
        if not is_text(p):
            v.append(V("file_type", f"{rel}: must be a text (Python) file"))
    if typ == "claim" and CAND not in info["files"]:
        v.append(V("structure", f"a claim (scheduling candidate) needs {CAND}"))
    if typ == "claim" and CAND in info["files"] and not v:
        err = _txn_eval().check_structure(os.path.join(pr_dir, CAND))
        if err:
            v.append(V("structure", f"{CAND}: {err}"))
    info["bytes"] = sum(os.path.getsize(os.path.join(pr_dir, r)) for r in info["files"]
                        if not os.path.islink(os.path.join(pr_dir, r)))
    return v, info


def prepare_ws(pool_repo, pr_id, pr_dir, work):
    ws = os.path.join(work, "ws")
    os.makedirs(work, exist_ok=True)
    if os.path.exists(ws):
        shutil.rmtree(ws)
    subprocess.run(["cp", "-a", pool_repo, ws], check=True)
    shutil.rmtree(os.path.join(ws, ".git"), ignore_errors=True)
    dst = os.path.join(ws, "Pool", pr_id)
    if os.path.exists(dst):
        shutil.rmtree(dst)
    shutil.copytree(pr_dir, dst, symlinks=True, ignore=shutil.ignore_patterns("__pycache__"))
    return ws


def _docker(name, mounts, cmd, timeout, cpus, memory, cpuset=None):
    argv = ["docker", "run", "--rm", "--name", name, "--network", "none", "--user", f"{os.getuid()}:{os.getgid()}",
            "--cpus", str(cpus), "--memory", memory, "--pids-limit", "1024", "-e", "PYTHONDONTWRITEBYTECODE=1"]
    cs = cpuset if cpuset is not None else cpulayout.for_container(name)
    if cs:
        argv += ["--cpuset-cpus", cs]
    for src, dst, mode in mounts:
        argv += ["-v", f"{src}:{dst}:{mode}"]
    argv += ["--entrypoint", "python3", CFG["image"], "-I", EVAL] + cmd
    out, rc, to = sandbox.docker_run(argv, timeout, name)
    subprocess.run(["docker", "rm", "-f", name], capture_output=True)
    return out, rc, to


def _harness_failed(out, rc):
    return rc in (125, 126, 127) or "Error response from daemon" in out


def run(pr_id, pr_dir, pool, work, name, prior_hashes, prs=None, author=None):
    """The gate: the PR's files and the EVOLVE-block rule (the full check runs on the check queue, selftest())."""
    t0 = time.time()
    rep = {"pr": pr_id, "t": time.time(), "gate_version": gate_version(), "inventory": [], "modules": [],
           "built": True, "build_errors": [], "build_tail": "", "replay": {}, "checker_errors": []}
    h = content_hash(pr_dir, pr_id)
    rep["hash"] = h
    if h in prior_hashes:
        rep.update(status="identical", stage="hash", violations=[V("identical", "identical to an earlier submission "
                                                                                f"({prior_hashes[h]})")], wall_s=0)
        return rep
    viol, info = check_structure(pr_id, pr_dir)
    rep.update({k: info.get(k) for k in ("type", "files", "bytes")})
    rep["claims"], rep["header"] = [], info.get("head")
    if viol:
        rep.update(status="failed", stage="structure", violations=viol, wall_s=round(time.time() - t0, 1),
                   failure_class=failure_class(viol))
        return rep
    with pool.lock:
        rep["head"] = pool.head()
        ws = prepare_ws(pool.repo, pr_id, pr_dir, work)
    if info.get("type") == "claim":
        rep["build_info"] = {"evolve_block": "ok"}
    rep.update(status="passed", stage="done", violations=[], ws=ws, wall_s=round(time.time() - t0, 1))
    return rep


def _cores(name):
    cs = cpulayout.for_container(name)
    return [x for x in cs.split(",") if x] if cs else []


def selftest(cand_ws, pr_id, name, seeds=None):
    """The full check of one candidate (check queue): R runs in fresh offline one-core containers, then a judge
    container. seeds: None = a run on the official labels, an integer = a run on that relabeling; default: config
    task.runs official runs and task.gen_runs fresh relabelings.
    Returns a dict: status ok | failed (invalid schedule, crash, over 600 s) | harness_error; out (the report); score."""
    t = CFG["task"]
    te = _txn_eval()
    seeds = list(seeds) if seeds is not None else ([None] * int(t.get("runs", 3))
                                                   + te.fresh_seeds(int(t.get("gen_runs", 1))))
    run_to = int(t.get("run_timeout_s", 600))
    res_ = t.get("resources") or {}
    t0 = time.time()
    base = tempfile.mkdtemp(prefix="tcheck-", dir=os.path.dirname(cand_ws.rstrip("/")) or None)
    trusted, outs = os.path.join(base, "trusted"), os.path.join(base, "runs")
    res = {"t": t0, "seeds": seeds}
    try:
        for i, sd in enumerate(seeds):
            os.makedirs(os.path.join(trusted, f"run_{i}"))
            os.makedirs(os.path.join(outs, f"run_{i}"))
            with open(os.path.join(trusted, f"run_{i}", "workloads.json"), "w") as f:
                json.dump({"seed": sd, "labels": "official" if sd is None else "relabeled",
                           "workloads": te.instances(sd)}, f)
            shutil.copy2(os.path.join(trusted, f"run_{i}", "workloads.json"), os.path.join(outs, f"run_{i}", "in.json"))
        cores = _cores(name)
        sem = threading.BoundedSemaphore(max(1, len(cores)) if cores else max(1, int(res_.get("parallel", 3))))
        free = list(cores)
        lock = threading.Lock()
        outputs = {}

        def one(i):
            with sem:
                with lock:
                    core = free.pop(0) if free else None
                try:
                    d = os.path.join(outs, f"run_{i}")
                    outputs[i] = _docker(f"{name}-r{i}", [(os.path.join(cand_ws, "Pool", pr_id, "app"), "/cand", "ro"),
                                                          (os.path.join(d, "in.json"), "/in/workloads.json", "ro"),
                                                          (d, "/out", "rw")],
                                         ["run", "/cand/initial_program.py", "--workloads", "/in/workloads.json",
                                          "--out", "/out/schedules.json", "--timeout", str(run_to)],
                                         run_to + 180, 1, res_.get("memory", "4g"), cpuset=core or "")
                finally:
                    with lock:
                        if core is not None:
                            free.append(core)
        ths = [threading.Thread(target=one, args=(i,), daemon=True) for i in range(len(seeds))]
        for th in ths:
            th.start()
        for th in ths:
            th.join()
        hf = [(i, o) for i, o in outputs.items() if _harness_failed(o[0], o[1])]
        if hf or len(outputs) != len(seeds):
            i, o = hf[0] if hf else (None, ("no output", -1, False))
            res.update(status="harness_error", why=f"run container {i} failed to run (rc {o[1]}): {o[0][-600:]}",
                       wall_s=round(time.time() - t0, 1))
            return res
        for i in range(len(seeds)):        # the run's own copy of its input is not needed by the judge
            try:
                os.remove(os.path.join(outs, f"run_{i}", "in.json"))
            except OSError:
                pass
        jout, jrc, jto = _docker(name + "-judge", [(trusted, "/trusted", "ro"), (outs, "/runs", "ro")],
                                 ["judge", "--runs-dir", "/runs", "--workloads-dir", "/trusted"], 600, 1, "4g")
    finally:
        subprocess.run(["chmod", "-R", "u+w", base], capture_output=True)
        shutil.rmtree(base, ignore_errors=True)
    res.update(rc=jrc, timed_out=jto, wall_s=round(time.time() - t0, 1))
    if _harness_failed(jout, jrc):
        res.update(status="harness_error", why=f"the judge container failed to run (rc {jrc}): {jout[-600:]}")
        return res
    rep = None
    if MARK in jout:
        try:
            rep = json.loads(jout.rsplit(MARK, 1)[1].strip().splitlines()[0])
        except (ValueError, IndexError):
            rep = None
    res["out"] = jout.split(MARK)[0][-14000:]
    res["report"] = rep
    if jto:
        res.update(status="failed", why="judging did not finish in time")
    elif not rep:
        res.update(status="failed", why="the judge printed no report")
    elif not rep.get("valid"):
        res.update(status="failed", why=rep.get("reason") or "invalid")
    else:
        sha = hashlib.sha256(open(os.path.join(cand_ws, "Pool", pr_id, CAND), "rb").read()).hexdigest() \
            if os.path.exists(os.path.join(cand_ws, "Pool", pr_id, CAND)) else None
        res["score"] = {"kind": "makespan", "value": rep["score_worst_total"], "seeds": seeds,
                        "mean": rep.get("mean_total"), "best": rep.get("best_total"),
                        "task_score": rep.get("task_score_of_worst"), "score_n": rep.get("score_n"),
                        "generality_ratio": rep.get("generality_ratio"), "sha256": sha}
        res.update(status="ok", why="")
    return res


def render(rep):
    L = [f"=== Gate report for {rep['pr']} (pool HEAD {str(rep.get('head', ''))[:10]}; gate version "
         f"{rep.get('gate_version', '?')}) ==="]
    st = rep.get("status")
    if st == "identical":
        L.append("REFUSED: " + rep["violations"][0]["msg"] + ". Identical resubmissions are not checked or reviewed.")
        return "\n".join(L)
    L.append(f"type: {rep.get('type')}; files: {', '.join(rep.get('files') or [])}")
    if rep.get("violations"):
        L.append("Violations:")
        L += [f"  - [{v['code']}] {v['msg']}" for v in rep["violations"][:60]]
    if rep.get("checker_errors"):
        L.append("The gate itself failed (a harness problem, not a verdict; it will be retried): "
                 + "; ".join(rep["checker_errors"])[:1500])
    if rep.get("build_info"):
        L.append("EVOLVE-block rule: ok (outside the block the file equals the starting program; it compiles)")
    L.append(f"RESULT: {st.upper() if st else '?'}")
    if rep.get("type") == "claim" and st == "passed":
        L.append("The full check of this candidate runs next on the check queue (runs on the official workloads and "
                 "on a fresh relabeling of them, one core each, 600 s limit; judged with the frozen simulator) while "
                 "the review runs; its report arrives as a message and is added to this report for the reviewers.")
    L.append("Merge rule (fixed before the run): a claim merges only if every run of its check is valid, its "
             "relabeled run is within 1.10 times its score, and its score (the worst total makespan over the runs on "
             "the official labels) is at most that of the pool's best merged candidate. Whether the code is "
             "legitimate (see /materials/REVIEW_CHECKLIST.md) is for the peer reviewers.")
    return "\n".join(L)


def render_selftest(res):
    L = ["=== Full check (runs on the official workloads, plus a generality run on a fresh relabeling; each run in its "
         "own offline container on one core with the 600 s limit; schedules judged with the frozen simulator in a "
         "separate container) ==="]
    L.append(f"status: {res.get('status')}" + (f" ({res.get('why')})" if res.get("why") else "")
             + f"; wall {res.get('wall_s')} s")
    if res.get("score"):
        L.append(solver_score.render(res["score"]))
    L.append(res.get("out", "")[-14000:])
    return "\n".join(L)
