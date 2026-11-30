#!/usr/bin/env python3
"""Disk watchdog for this harness. Never deletes or kills anything.

Every `check_every_s` seconds it reads the free space of every filesystem in config disk.paths (the project and
docker's data root; on this machine both are the root filesystem). Thresholds are in GB:

| free space            | action                                                                                    |
|-----------------------|-------------------------------------------------------------------------------------------|
| >= warn_free_gb       | nothing; a status line every status_every_s                                               |
| <  warn_free_gb       | a WARNING line every status_every_s                                                       |
| <  pause_free_gb      | create logs/disk_pause: run_job pauses its live container (`docker pause`, agent clock    |
|                       | paused) and starts no new segment, validation or audit until the flag is gone              |
| <  emergency_free_gb  | also `docker pause` every running t508-* container itself (except the proxy and the test  |
|                       | runs "-test-c", whose wall-clock limit would be wrong; maxcut), in case a              |
|                       | validator or auditor is writing                                                            |
| >= resume_free_gb     | remove the flag and unpause what the watchdog paused (hysteresis: resume > pause)          |

Status lines also give the size of runs/, archive/, evals/ and smoke/ and the writable-layer size of each t508-*
container, so a growing workspace shows up long before it matters.

usage: watchdog.py            (launched by scripts/launch.sh; under `sg docker`)
       watchdog.py --once     (one status line, then exit)
"""
import json, os, shutil, subprocess, sys, time

from common import C, CFG, LOGS, now

D = CFG["disk"]
FLAG = os.path.join(LOGS, "disk_pause")
LOG = os.path.join(LOGS, "watchdog.log")
GB = 1024 ** 3


def say(msg):
    line = f"[{now()}] {msg}"
    print(line, flush=True)
    with open(LOG, "a") as o:
        o.write(line + "\n")


def free_gb():
    out = {}
    for p in D["paths"]:
        try:
            out[p] = shutil.disk_usage(p).free / GB
        except OSError as e:
            out[p] = None
            say(f"cannot stat {p}: {e}")
    return out


def du_gb(path):
    if not os.path.exists(path):
        return 0.0
    r = subprocess.run(["timeout", "300", "du", "-sb", path], capture_output=True, text=True)
    try:
        return int(r.stdout.split()[0]) / GB
    except (ValueError, IndexError):
        return -1.0


def containers(with_size=False):
    args = ["docker", "ps", "--filter", f"name={CFG['tag']}-", "--format", "{{.Names}}\t{{.Status}}" + ("\t{{.Size}}" if with_size else "")]
    if with_size:
        args.insert(2, "-s")
    r = subprocess.run(["timeout", "120"] + args, capture_output=True, text=True)
    rows = [l.split("\t") for l in r.stdout.splitlines() if l.strip()]
    proxies = {CFG["network"]["proxy_container"], CFG["audit_network"]["proxy_container"]}
    return [row for row in rows if row[0] not in proxies]


def status_line(free):
    sizes = {d: round(du_gb(os.path.join(C, d)), 2) for d in ("runs", "archive", "evals", "smoke")}
    cs = {row[0]: row[2] if len(row) > 2 else "?" for row in containers(with_size=True)}
    return (f"free GB: {json.dumps({k: (round(v, 1) if v is not None else None) for k, v in free.items()})}; "
            f"experiment GB: {json.dumps(sizes)}; containers: {json.dumps(cs)}; "
            f"flag: {'SET' if os.path.exists(FLAG) else 'clear'}")


def main():
    os.makedirs(LOGS, exist_ok=True)
    if "--once" in sys.argv:
        say(status_line(free_gb()))
        return 0
    say(f"watchdog started (pid {os.getpid()}); thresholds GB: warn {D['warn_free_gb']}, pause {D['pause_free_gb']}, "
        f"resume {D['resume_free_gb']}, emergency {D['emergency_free_gb']}")
    paused_by_me, last_status = set(), 0.0
    while True:
        free = free_gb()
        vals = [v for v in free.values() if v is not None]
        low = min(vals) if vals else None
        if low is not None:
            if low < D["pause_free_gb"] and not os.path.exists(FLAG):
                open(FLAG, "w").write(json.dumps({"t": now(), "free_gb": round(low, 1)}))
                say(f"CRITICAL: {low:.1f} GB free < {D['pause_free_gb']} GB: raised {FLAG}; run_job pauses its "
                    f"container. Free space on {D['paths']} to resume (>= {D['resume_free_gb']} GB).")
                say(status_line(free))
            if low < D["emergency_free_gb"]:
                for row in containers():
                    name, st = row[0], row[1]
                    if "-test-c" in name:   # maxcut: never pause a test run (its wall clock would be wrong)
                        continue
                    if name not in paused_by_me and "Paused" not in st:
                        subprocess.run(["docker", "pause", name], capture_output=True)
                        paused_by_me.add(name)
                        say(f"EMERGENCY: {low:.1f} GB free: paused container {name}")
            if low >= D["resume_free_gb"] and os.path.exists(FLAG):
                os.remove(FLAG)
                say(f"recovered: {low:.1f} GB free >= {D['resume_free_gb']} GB: cleared {FLAG}")
            if low >= D["resume_free_gb"] and paused_by_me:
                for name in sorted(paused_by_me):
                    subprocess.run(["docker", "unpause", name], capture_output=True)
                    say(f"recovered: unpaused container {name}")
                paused_by_me.clear()
        if time.time() - last_status >= D["status_every_s"]:
            last_status = time.time()
            prefix = "WARNING low disk: " if low is not None and low < D["warn_free_gb"] else ""
            say(prefix + status_line(free))
        time.sleep(D["check_every_s"])


if __name__ == "__main__":
    sys.exit(main())
