#!/usr/bin/env python3
"""Run a shell command in the Lean image (mathx-lean:lml-0dc41a5: Lean v4.36.0-rc2, LML@0dc41a5, Mathlib prebuilt)
with a workspace mounted at /workspace, offline, read-only root. The trusted checker of the run is mounted at /check.
The workspace must be a copy of the pool (posthoc_eval/snapshot/pool_repo) without .lake/packages: the image links
the prebuilt packages there.

usage (needs the docker group):
  sg docker -c "<root>/.envs/bin/python3.12 -I <this file> <workspace> '<shell command>' [timeout_s]"
examples:
  ... lean_run.py /path/ws 'lake build Scratch.Ref'
  ... lean_run.py /path/ws 'lake env lean Scratch/Probe.lean'
  ... lean_run.py /path/ws 'lake env lean --run /check/TrustedCheck.lean --decls Pool -- Pool.P0029.hasLowerBound_of_lt_two'
Prints the command's output (stdout+stderr) and exits with its exit code."""
import os, subprocess, sys, uuid

IMG = "mathx-lean:lml-0dc41a5"
CHECK = "<root>/changes/0.3_math_sliding_window/compose/image/check"


def main(a):
    if len(a) < 2:
        print(__doc__)
        return 2
    ws, cmd = os.path.realpath(a[0]), a[1]
    to = int(a[2]) if len(a) > 2 else 3600
    if not os.path.isdir(ws):
        print(f"no workspace {ws}")
        return 2
    name = f"posthoc-lean-{uuid.uuid4().hex[:8]}"
    argv = ["docker", "run", "--rm", "--name", name, "--network", "none", "--read-only",
            "--tmpfs", "/tmp:rw,exec,size=8g", "--user", f"{os.getuid()}:{os.getgid()}", "--cpus", os.environ.get("LEAN_RUN_CPUS", "4"),
            "--memory", os.environ.get("LEAN_RUN_MEM", "12g"), "--pids-limit", "4096", "--workdir", "/workspace", "--init",
            "-e", "HOME=/tmp", "-e", "ELAN_HOME=/opt/elan", "-e", "LANG=C.UTF-8",
            "-e", "PATH=/opt/elan/bin:/usr/local/sbin:/usr/local/bin:/usr/sbin:/usr/bin:/sbin:/bin",
            "-v", f"{ws}:/workspace:rw", "-v", f"{CHECK}:/check:ro", IMG, "bash", "-c", cmd]
    try:
        p = subprocess.run(argv, capture_output=True, text=True, errors="replace", timeout=to)
    except subprocess.TimeoutExpired as e:
        subprocess.run(["docker", "kill", name], capture_output=True)
        out = e.stdout.decode(errors="replace") if isinstance(e.stdout, bytes) else (e.stdout or "")
        print(out[-20000:])
        print(f"TIMEOUT after {to} s")
        return 124
    out = p.stdout + p.stderr
    print(out[-60000:])
    return p.returncode


sys.exit(main(sys.argv[1:]))
