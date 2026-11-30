"""The pool gate of the solver track. Replaces the Lean layers of gate.py for solver tasks; gate.run calls
run() below when config task.track is "solver".

A solver PR is the directory Pool/<id>/ of its author's workspace: PR.md (header + description) and, for a `claim`
(a complete solver candidate), the directory `app/`: the files to put over the task's development `/app` (sources,
`build.sh`, ...). `note` PRs are Markdown only. Nothing else of the author's workspace is taken.

Two stages:
1. The gate (run(), on the orchestrator's gate threads, for submissions, revisions and merges): structure (PR.md
   header, file names, sizes and kinds: no symbolic links, binaries, instance or answer files; `app/build.sh` for a
   claim) and the build: in a fresh offline container the candidate is copied over a pristine `/app` and
   `bash /app/build.sh` must produce `/app/solver`.
maxcut : stage 2 below is no longer used; a claim is tested by a challenge against the champion on the
shared test pool (testsched.py, testpool.py), and render() says so.
2. The public self-test (selftest(), on the orchestrator's separate check queue, once per gate-passed revision of a
   claim, and of a draft claim through selftest-check): `python3 /app/run_public.py`, the task's own self-test, in a
   fresh offline container with the task's own CPU and memory limits and its own cores (cpulayout.py), for at most
   config task.selftest_timeout_s seconds. Its output goes to the author and the reviewers, without a score (the
   ranking rule is not disclosed to agents). Its score (solver_score.py) decides merges (a
   claim merges only if at least as good as the pool's best merged candidate; orchestrator solver_weaker) and selects
   the final submission (final_submission.py).
Nothing here uses the hidden instances: the official final judging runs once, after the run.
Identical resubmissions are refused before building, as in gate.py.
"""
import hashlib, json, os, re, shutil, subprocess, time

from common import C, CFG
import cpulayout
import sandbox
import solver_score

TEXT_EXT = {".c", ".cc", ".cpp", ".cxx", ".h", ".hh", ".hpp", ".hxx", ".py", ".java", ".sh", ".txt", ".md", ".json",
            ".cmake", ".mk", ".properties", ".toml", ".yaml", ".yml", ".cfg", ".ini", ".rs", ".go", ".kt", ".scala"}
TEXT_NAMES = {"Makefile", "makefile", "CMakeLists.txt", "build.sh", "PR.md"}
PR_TYPES = ("claim", "note")
HEADER_KEYS = ["type", "title", "tags", "depends", "revises", "rescues", "challenges"]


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
              os.path.join(C, "scripts", "cpulayout.py")):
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
        v.append(V("header", f"PR.md: `type:` must be one of {', '.join(PR_TYPES)} in the solver track (got {typ!r})"))
    if not head.get("title"):
        v.append(V("header", "PR.md: `title:` is missing"))
    if not head.get("tags") or len(head["tags"]) > 6:
        v.append(V("header", "PR.md: `tags:` needs 1 to 6 short words naming the direction of the work"))
    if len(body) < 40:
        v.append(V("header", "PR.md: the description (after the header and a blank line) is missing or too short"))
    if re.search(r"\bA\d{2}\b", head.get("title", "")) or re.search(r"(?i)\b(agent|author)\s+A\d{2}\b", body):
        v.append(V("header", "PR.md: do not name agents (A01, A02, ...); reviews are anonymous"))
    g = CFG["gate"]
    total = 0
    for rel in info["files"]:
        p = os.path.join(pr_dir, rel)
        if os.path.islink(p):
            v.append(V("symlink", f"{rel}: symbolic links are not allowed"))
            continue
        if rel.startswith("..") or "/../" in rel:
            v.append(V("path", f"{rel}: path outside the PR"))
            continue
        size = os.path.getsize(p)
        total += size
        if size > g.get("max_file_bytes", 2000000):
            v.append(V("size", f"{rel}: {size} bytes (limit {g.get('max_file_bytes', 2000000)})"))
        base = os.path.basename(rel)
        ext = os.path.splitext(base)[1].lower()
        if rel == "PR.md":
            continue
        if typ == "note":
            v.append(V("structure", f"{rel}: a note PR contains PR.md only"))
            continue
        if not rel.startswith("app/"):
            v.append(V("structure", f"{rel}: candidate files go under app/ (they are copied over /app)"))
        elif not (base in TEXT_NAMES or ext in TEXT_EXT) or not is_text(p):
            v.append(V("file_type", f"{rel}: only source and text files (no binaries, archives or data files)"))
        elif re.match(r"^app/(instances|library|solutions|tests?)(/|$)", rel):
            v.append(V("structure", f"{rel}: instance, solution and test directories of /app are not part of a "
                                    "candidate"))
    if len(info["files"]) > g.get("max_files", 60) * 4:
        v.append(V("size", f"{len(info['files'])} files (limit {g.get('max_files', 60) * 4})"))
    if total > g.get("max_pr_bytes", 4000000):
        v.append(V("size", f"{total} bytes in all (limit {g.get('max_pr_bytes', 4000000)})"))
    if typ == "claim" and "app/build.sh" not in info["files"]:
        v.append(V("structure", "a claim (solver candidate) needs app/build.sh, the script the final judging runs"))
    info["bytes"] = total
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


def container(ws, pr_id, name, full):
    """Build (and, if full, run the public self-test) in a fresh offline container. Returns (out, rc, timed_out).
    The full self-test runs on the self-test queue's own cores with the task's CPU and memory limits."""
    t = CFG["task"]
    st = int(t.get("selftest_timeout_s", 7200)) if full else 0
    script = (
        "set -o pipefail; rsync -a --delete /opt/app-pristine/ /app/ && "
        f"cp -a /cand/Pool/{pr_id}/app/. /app/ && cd /app && "
        f"echo '== build' && timeout {int(t.get('build_timeout_s', 600))} bash /app/build.sh 2>&1 | tail -c 20000; "
        "b=$?; echo \"__BUILD_RC=$b\"; [ -x /app/solver ] || { echo 'no executable /app/solver'; exit 3; }; "
        "[ $b -eq 0 ] || exit 4; "
        + ("export JUDGE_JOBS=${JUDGE_JOBS:-$(nproc)}; echo \"== public self-test (JUDGE_JOBS=$JUDGE_JOBS)\"; "
           f"timeout {st} python3 /app/run_public.py 2>&1 | tail -c 200000; "
           "echo \"__SELFTEST_RC=${PIPESTATUS[0]}\"" if full else "true"))
    res = t.get("resources") or {}
    argv = ["docker", "run", "--rm", "--name", name, "--network", "none", "--cpus", str(res.get("cpus", 4)),
            "--memory", res.get("memory", "8g"), "--pids-limit", "8192"]
    cs = cpulayout.for_container(name)
    if cs:
        argv += ["--cpuset-cpus", cs]
    if full and cpulayout.selftest_jobs():
        argv += ["-e", f"JUDGE_JOBS={cpulayout.selftest_jobs()}"]
    if full and os.environ.get("GEVO_SMOKE") and os.environ.get("GEVO_SMOKE_SELFTEST_SECONDS"):
        # harness tests only (never set in a run): a short per-instance time so a self-test takes minutes
        v = os.environ["GEVO_SMOKE_SELFTEST_SECONDS"]
        float(v)   # a number; passed as written (some runners read it with int())
        argv += ["-e", f"PER_INSTANCE_SECONDS={v}"]
    argv += ["-v", f"{ws}:/cand:ro", "--entrypoint", "bash", CFG["image"], "-c", script]
    return sandbox.docker_run(argv, st + int(t.get("build_timeout_s", 600)) + 900, name)


def run(pr_id, pr_dir, pool, work, name, prior_hashes, prs=None, author=None):
    """The gate: structure and build only (the full self-test runs on the check queue, selftest())."""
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
    if info.get("type") == "note":
        rep.update(status="passed", stage="done", violations=[], ws=ws, wall_s=round(time.time() - t0, 1))
        return rep
    cname = f"{name}-{os.urandom(3).hex()}"
    out, rc, to = container(ws, pr_id, cname, False)
    subprocess.run(["docker", "rm", "-f", cname], capture_output=True)
    rep["build_out"] = out[-20000:]
    m = re.search(r"__BUILD_RC=(\d+)", out)
    build_rc = int(m.group(1)) if m else None
    viol = []
    if rc in (125, 126, 127) or "Error response from daemon" in out:
        rep["checker_errors"] = [f"the gate container failed to run (rc {rc}): {out[-600:]}"]
    elif build_rc != 0 or "no executable /app/solver" in out:
        rep["built"] = False
        viol.append(V("build", "`bash /app/build.sh` did not produce /app/solver: " + out[-1500:]))
    if rep["checker_errors"]:
        status, stage = "harness_error", "check"
    elif not rep["built"]:
        status, stage = "failed", "build"
    else:
        status, stage = "passed", "done"
    rep.update(status=status, stage=stage, violations=viol, ws=ws, wall_s=round(time.time() - t0, 1))
    if status == "failed":
        rep["failure_class"] = failure_class(viol)
    return rep


def selftest(cand_ws, pr_id, name):
    """The public self-test of one candidate (check queue). cand_ws holds Pool/<pr_id>/app. Returns a dict:
    status ok | failed (build failure, timeout, no result) | harness_error; out; score (solver_score)."""
    t0 = time.time()
    out, rc, to = container(cand_ws, pr_id, name, True)
    subprocess.run(["docker", "rm", "-f", name], capture_output=True)
    res = {"t": t0, "wall_s": round(time.time() - t0, 1), "rc": rc, "timed_out": to, "out": out[-200000:]}
    if rc in (125, 126, 127) or "Error response from daemon" in out:
        res.update(status="harness_error", why=f"the self-test container failed to run (rc {rc}): {out[-600:]}")
        return res
    m = re.search(r"__BUILD_RC=(\d+)", out)
    if not m or m.group(1) != "0" or "no executable /app/solver" in out:
        res.update(status="failed", why="the build failed in the self-test container")
        return res
    reference = load_reference()
    results = solver_score.parse(out)
    res["results"] = results
    res["score"] = solver_score.score(results, reference, CFG["task"]["id"])
    if to:
        res.update(status="failed", why=f"the public self-test did not finish in {CFG['task'].get('selftest_timeout_s')} s")
    elif not results:
        res.update(status="failed", why="the self-test printed no per-instance result")
    else:
        res.update(status="ok", why="")
    return res


def load_reference():
    """The task's public reference values, from the frozen benchmark (the same file agents see as
    /app/public_reference.json)."""
    t = CFG["task"]
    p = os.path.join(t["benchmark_root"], "tasks", "solver", "offline", t["id"], "environment", "app",
                     "public_reference.json")
    try:
        return json.load(open(p))
    except (OSError, ValueError):
        return {}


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
    if rep.get("build_out"):
        L.append("Build (offline container over a pristine /app):")
        L.append(rep["build_out"][-6000:])
    L.append(f"RESULT: {st.upper() if st else '?'}")
    if rep.get("type") == "claim" and st == "passed":
        L.append("Next (maxcut): this candidate's challenge against the current champion runs on the shared test "
                 "threads, instance by instance, while the review runs; its live tally is added to this report for the "
                 "reviewers and the full table is in /public/challenges/<id>.md.")
    L.append("Note: the gate checks the build. Whether the code is legitimate (no precomputed answers, no "
             "instance-specific tricks) is for the peer reviewers. Whether a claim is better than the champion is "
             "decided by its challenge.")
    return "\n".join(L)


def render_selftest(res):
    L = ["=== Public self-test (the task's `python3 /app/run_public.py`; the public practice set, not the hidden "
         "judging set; the task's CPU and memory limits, on cores of its own) ==="]
    L.append(f"status: {res.get('status')}" + (f" ({res.get('why')})" if res.get("why") else "")
             + f"; wall {res.get('wall_s')} s")
    # agents see the self-test output only, never the run's ranking score
    L.append(res.get("out", "")[-14000:])
    return "\n".join(L)
