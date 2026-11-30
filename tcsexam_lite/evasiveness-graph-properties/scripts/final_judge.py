#!/usr/bin/env python3
"""Hidden-instance judging of a solver run's final submission (solver track; operator only, after the run).

usage: python3 -I final_judge.py <run> [--app DIR] [--tag NAME]
       (<run> "smoke..." judges a test directory under smoke/ instead of runs/r<run>/)
       (DIR defaults to runs/r<run>/final/app, written by final_submission.py; NAME labels the output directory)

It uses the benchmark's own tooling, from the project's copy of the frozen checkout and its venv (the ones
scripts/build_images.sh made), and changes nothing the official judging decides:
1. `tcsexam prepare` writes a Harbor job and a staged copy of the task, on the operator side (no agent container).
2. In the staged copy, `solution/` is deleted unread and replaced by a `solve.sh` that copies DIR over `/app`; the
   job's agent becomes Harbor's `oracle`, which runs that script in the task's development environment. So the
   judged `/app` is exactly DIR, and no model is involved.
3. `python -m tcsexam.harbor_launch run --config <job> --yes`: the official offline verifier controller rebuilds
   `/app` with `bash /app/build.sh` and judges `/app/solver` on the hidden instances, with the task's own limits.
4. `tcsexam solver-score` turns the final instance records into the task's relative score against the fixed Lite
   reference (docs/scoring.md).
Writes runs/r<run>/final/judge[-NAME]/ (job, Harbor job directory, records, solver-score output, summary.json) and
prints the score. The hidden instances and the verifier's files stay in the verifier's containers and job directory,
which no agent ever sees.
"""
import glob, json, os, shutil, subprocess, sys
from datetime import datetime

from common import C, CFG

SF = "__GE_ROOT__"
SRC = os.path.join(SF, ".envs", "cache", "tcsexam_src_2195a1c")
VENV = os.path.join(SF, ".envs", "venvs", "tcsexam")
CACHE = os.path.join(SF, ".envs", "cache", "tcsexam")


def L(msg):
    print(f"[{datetime.now().isoformat(timespec='seconds')}] {msg}", flush=True)


def env():
    e = dict(os.environ, TCSEXAM_CACHE=CACHE, PIP_CACHE_DIR=os.path.join(SF, ".envs", "cache", "pip"),
             XDG_CACHE_HOME=os.path.join(SF, ".envs", "cache", "xdg"))
    e.setdefault("ANTHROPIC_API_KEY", "unused-oracle-agent")   # prepare checks the agent settings; oracle sends nothing
    return e


def run(cmd, log, cwd=SRC, check=True):
    L("$ " + " ".join(cmd))
    with open(log, "a") as f:
        p = subprocess.run(cmd, cwd=cwd, env=env(), stdout=f, stderr=subprocess.STDOUT, text=True)
    if check and p.returncode != 0:
        raise SystemExit(f"command failed (rc {p.returncode}); see {log}")
    return p.returncode


ADMISSION_SHA256 = "229333b6217a97a9030d803c077fc717a86358d7eb5eb1fe8d3ec3d0c9938f9c"   # assets/.../admission.py @2195a1c
CAPS_OLD = "'CapAdd': ['CHOWN', 'SETUID', 'SETGID', 'DAC_OVERRIDE', 'KILL']"
CAPS_NEW = "'CapAdd': ['CHOWN', 'SETUID', 'SETGID', 'DAC_OVERRIDE', 'KILL', 'FOWNER']"
# Second fix: the scorers of these tasks pin each instance to
# sorted(os.sched_getaffinity(0))[i % jobs], a HOST cpu id, while the judge runtime (execution.install) by default
# treats `taskset -c` arguments as indices relative to the worker's cpus and rejects any index >= their count. A
# worker reserved on host cpu 3 therefore fails at once. "relative_cpu_indices": false in the task's
# /opt/public_judge/task.json makes the runtime use the scorer's (already allowed) cpu id as it is. Reviewed files only:
ABS_PIN = "sorted(os.sched_getaffinity(0))[i % jobs]"
TASK_JSON_SHA256 = {"mr-roadef2012": "a00fc54c973e9318f57dcd353aa0e66f4e315ed116352506239ba5cd8d7a43e5",
                    "maxcut-mqlib": "39f9bb3d9773831bb1b6a9ec0827c3e36da2b3057a21963a86787d8eff8bc52b",
                    "qbf-qbfeval": "fafb325115dba7b6344619764da2b01e7e94e57c2416773117e9f8ae1a54c481"}


def fowner_image(tdir, out, log):
    """Build the derived verifier image (see main, step 2b) and point the staged task at it."""
    import hashlib, re
    toml = os.path.join(tdir, "task.toml")
    text = open(toml).read()
    m = re.search(r'(\[verifier\.environment\][^\[]*?docker_image\s*=\s*")([^"]+)(")', text, re.S)
    if not m:
        raise SystemExit(f"no [verifier.environment] docker_image in {toml}")
    base = m.group(2)
    ctx = os.path.join(out, "fowner_image")
    os.makedirs(ctx)
    src = subprocess.run(["docker", "run", "--rm", "--network", "none", "--entrypoint", "cat", base,
                          "/opt/public_judge/admission.py"], capture_output=True, text=True, check=True).stdout
    sha = hashlib.sha256(src.encode()).hexdigest()
    if sha != ADMISSION_SHA256 or src.count(CAPS_OLD) != 1:
        raise SystemExit(f"{base}: admission.py is not the reviewed version (sha256 {sha}); not patching it")
    open(os.path.join(ctx, "admission.py"), "w").write(src.replace(CAPS_OLD, CAPS_NEW))
    dockerfile = f"FROM {base}\nCOPY admission.py /opt/public_judge/admission.py\n"
    changes = [{"file": "/opt/public_judge/admission.py", "base_sha256": sha, "change": [CAPS_OLD, CAPS_NEW]}]
    def cat(path):
        return subprocess.run(["docker", "run", "--rm", "--network", "none", "--entrypoint", "cat", base, path],
                              capture_output=True, text=True, check=True).stdout
    scoring = cat("/opt/public_judge/scoring.py")
    if ABS_PIN in scoring:   # the second fix, for the scorers that pin with host cpu ids
        tj = cat("/opt/public_judge/task.json")
        tsha = hashlib.sha256(tj.encode()).hexdigest()
        if TASK_JSON_SHA256.get(CFG["task"]["id"]) != tsha:
            raise SystemExit(f"{base}: task.json is not the reviewed version (sha256 {tsha}); not patching it")
        cfgj = json.loads(tj)
        if "relative_cpu_indices" in cfgj:
            raise SystemExit(f"{base}: task.json already sets relative_cpu_indices; review it first")
        cfgj["relative_cpu_indices"] = False
        open(os.path.join(ctx, "task.json"), "w").write(json.dumps(cfgj, indent=2) + "\n")
        dockerfile += "COPY task.json /opt/public_judge/task.json\n"
        changes.append({"file": "/opt/public_judge/task.json", "base_sha256": tsha,
                        "change": "added \"relative_cpu_indices\": false (the scorer pins with host cpu ids)"})
    open(os.path.join(ctx, "Dockerfile"), "w").write(dockerfile)
    tag = "tcsexam-verifier-fowner-" + CFG["task"]["id"] + ":" + base.rsplit(":", 1)[-1]
    run(["docker", "build", "-t", tag, ctx], log, cwd=ctx)
    open(toml, "w").write(text[:m.start(2)] + tag + text[m.end(2):])
    L(f"verifier image {base} -> {tag}: " + "; ".join(c["file"] for c in changes) + " (nothing else changed)")
    return {"base_image": base, "derived_image": tag, "changes": changes}


def main(argv):
    if not argv or argv[0] in ("-h", "--help"):
        print(__doc__)
        return 0
    rn = argv[0]
    # a harness test judges under smoke/<name> (never runs/, which marks an experiment as run)
    rd = os.path.join(C, "smoke", rn) if rn.startswith("smoke") else os.path.join(C, "runs", f"r{rn}")
    app = os.path.join(rd, "final", "app")
    tag = None
    if "--app" in argv:
        app = os.path.abspath(argv[argv.index("--app") + 1])
    if "--tag" in argv:
        tag = argv[argv.index("--tag") + 1]
    t = CFG["task"]
    if t["track"] != "solver":
        raise SystemExit("final_judge.py is for solver tasks (Lean tasks are graded by final_submission.py)")
    if not os.path.isfile(os.path.join(app, "build.sh")):
        raise SystemExit(f"{app} has no build.sh: run final_submission.py first, or pass --app")
    out = os.path.join(rd, "final", "judge" + (f"-{tag}" if tag else ""))
    if os.path.exists(out):
        raise SystemExit(f"{out} exists: move it aside first (judging results are kept, never overwritten)")
    os.makedirs(out)
    log = os.path.join(out, "judge.log")
    tc = os.path.join(VENV, "bin", "tcsexam")
    job = os.path.join(out, "job.json")
    # 1. the official job and a staged copy of the task
    run([tc, "prepare", "--suite", "lite", "--track", "solver", "--task", t["id"], "--solver-protocol", "offline",
         "--agent", "claude-code", "--model", "claude-opus-5-5", "--cache", CACHE, "--output", job], log)
    cfg = json.load(open(job))
    if len(cfg.get("tasks") or []) != 1:
        raise SystemExit(f"expected one task in {job}, found {len(cfg.get('tasks') or [])}")
    tdir = cfg["tasks"][0]["path"]
    # 2. the oracle agent runs our solve.sh, which installs DIR as /app (the official solution/ is deleted unread)
    sol = os.path.join(tdir, "solution")
    subprocess.run(["chmod", "-R", "u+w", sol], capture_output=True)
    shutil.rmtree(sol, ignore_errors=True)
    os.makedirs(sol)
    shutil.copytree(app, os.path.join(sol, "app"), symlinks=True)
    with open(os.path.join(sol, "solve.sh"), "w") as f:
        f.write("#!/bin/bash\n# final judging: install the run's final submission as /app (no model).\n"
                "set -euo pipefail\n"
                "# owned by root, as an agent's /app is (the judge's workers chmod /app and may not own other uids)\n"
                "cp -a --no-preserve=ownership /solution/app/. /app/\nchown -R 0:0 /app\nls -la /app | head -40\n")
    os.chmod(os.path.join(sol, "solve.sh"), 0o755)
    cfg["agents"] = [{"name": "oracle"}]
    cfg["jobs_dir"] = os.path.join(out, "jobs")
    json.dump(cfg, open(job, "w"), indent=1)
    # 2b. the one infrastructure fix: the official controller
    # starts its judging workers with CapDrop ALL and CapAdd CHOWN, SETUID, SETGID, DAC_OVERRIDE, KILL, but the
    # worker's first step, own_tree("/app") (chown to 65534, then chmod), needs CAP_FOWNER, so every worker exits
    # before judging (checked on this host with the same capabilities; the same at upstream HEAD 29e5ae6). A derived
    # verifier image adds FOWNER to that list and changes nothing else: same instances, checker, limits and
    # scoring; build and solve commands still run as uid 65534 with no_new_privs.
    summary_fix = fowner_image(tdir, out, log)
    cfg_note = {"infrastructure_fix": summary_fix}
    json.dump(cfg_note, open(os.path.join(out, "infrastructure_fix.json"), "w"), indent=1)
    # 3. the official offline judging
    rc = run([os.path.join(VENV, "bin", "python"), "-m", "tcsexam.harbor_launch", "run", "--config", job, "--yes"], log,
             check=False)
    L(f"harbor exited with rc {rc}")
    results = sorted(glob.glob(os.path.join(out, "jobs", "**", "result.json"), recursive=True))
    summary = {"task": t["id"], "app": app, "job": job, "harbor_rc": rc, "results": results, "t": datetime.now().isoformat(),
               "infrastructure_fix": summary_fix}
    # 4. the relative score from the final instance records
    # the verifier's per-instance outcomes (verifier/metric_detail.json) as the record list of docs/scoring.md
    recs = []
    for md in sorted(glob.glob(os.path.join(out, "jobs", "**", "verifier", "metric_detail.json"), recursive=True)):
        d = json.load(open(md))
        summary["task_reward"] = d.get("reward")
        rows = []
        for name, r in sorted((d.get("per_instance") or {}).items()):
            # the scorers write free-form statuses ("timeout after 900.0s", "invalid solution (...)",
            # "ok (solver note: ...)"); solver-score accepts only "ok" or its fixed failure statuses. Read them as the
            # official tests/runtime/metric_adapter.py does: "ok..." with a numeric A is valid, all else a solver
            # failure (scores 0); the scorer's own text is kept as "detail".
            raw, a = str(r.get("status", "")), r.get("A")
            num = isinstance(a, (int, float)) and not isinstance(a, bool) and a == a and abs(a) != float("inf")
            st = ("ok" if num or isinstance(r.get("solved"), bool) else "error") if raw.startswith("ok") else \
                 "timeout" if raw.startswith("timeout") else "build_failed" if raw == "build_error" else "invalid"
            row = {"instance": name, "status": st, "detail": raw}
            for k in ("A", "solved"):
                if k in r and st == "ok":
                    row[k] = r[k]
            rows.append(row)
        rp = os.path.join(out, "final_records.json")
        json.dump(rows, open(rp, "w"), indent=1)
        recs.append(rp)
    summary["records"] = recs
    if not recs:   # say why: the verifier's own error, the worker log's last line, Harbor's exception, partial count
        why = []
        for f in sorted(glob.glob(os.path.join(out, "jobs", "**", "environment-error.json"), recursive=True)):
            e = json.load(open(f))
            why.append(e.get("reason"))
            m = glob.glob(os.path.join(os.path.dirname(f), (e.get("reason") or "").rsplit("see ", 1)[-1].strip()))
            if m:
                tail = [x for x in open(m[0], "rb").read().decode("utf-8", "replace").splitlines() if x.strip()]
                why.append("".join(c for c in tail[-1] if c.isprintable()).strip()[-300:] if tail else "")
        for f in sorted(glob.glob(os.path.join(out, "jobs", "**", "exception.txt"), recursive=True)):
            why.append(open(f).read().strip().splitlines()[-1][:200])
        for f in glob.glob(os.path.join(out, "jobs", "**", "verifier", "partial-results.json"), recursive=True):
            why.append(f"partial-results.json: {len(json.load(open(f)).get('per_instance') or {})} instances judged"
                       " (verifier did not finish)")
        summary["no_records_reason"] = why or ["no verifier output at all"]
    if recs:
        sc = os.path.join(out, "solver_score.json")
        r2 = run([tc, "solver-score", "--task", t["id"], "--records", recs[-1], "--reference", "lite", "--output", sc],
                 log, check=False)
        if r2 == 0 and os.path.exists(sc):
            summary["solver_score"] = json.load(open(sc))
    json.dump(summary, open(os.path.join(out, "summary.json"), "w"), indent=1)
    print(json.dumps({k: summary.get(k) for k in ("task", "harbor_rc", "task_reward", "records")}, indent=1))
    if summary.get("solver_score"):
        print("relative_score:", summary["solver_score"].get("relative_score"))
    else:
        print(f"no solver-score result: inspect {out} (records found: {len(recs)})")
        for w in summary.get("no_records_reason") or []:
            print("  ", w)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
