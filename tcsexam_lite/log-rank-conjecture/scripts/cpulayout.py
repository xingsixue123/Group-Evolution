"""CPU sets of the solver track's containers (parallel self-test slots).

The official public runners of mr, qbf and maxcut pin instance i to core `i % jobs` with `taskset -c`. A container
limited only by `--cpus` still sees every host core, so every container's self-test would land on host cores 0, 1,
... and contend there. Here each solver-track container gets a fixed `--cpuset-cpus`, and the image's `taskset`
wrapper (image/docker/taskset) maps the runner's core index onto the container's own cores.

Layout (config "cpusets" and "check_slots", solver tasks only):
- the public self-test slots: `check_slots` slots of `selftest_cpus` cores each, taken from the last host cores and
  used by nothing else. Check thread i runs its self-tests in containers named "...-selftest-s<i>-..." on slot i's
  cores, so self-tests run in parallel without sharing a core (each instance keeps a core of its own, so a self-test
  measures what it would measure alone). A self-test container without a slot in its name (final_submission.py,
  after the run) uses slot 0;
- each agent's containers (main, side, helper; names containing "-aNN-"): `agent_cpus` cores taken round-robin from
  the remaining cores;
- everything else (gate builds, merges): all remaining cores.
"""
import math, os, re

from common import CFG


def layout():
    c = CFG.get("cpusets") or {}
    if not c.get("enabled"):
        return None
    cpus = sorted(os.sched_getaffinity(0))
    k = max(1, int(c.get("selftest_cpus", 4)))
    n = max(1, int(CFG.get("check_slots", 1)))
    while n > 1 and n * k > len(cpus) - 2:   # keep at least two cores for the agents, gate builds and merges
        n -= 1
    if n * k >= len(cpus):
        k = max(1, len(cpus) // 2)
    st = cpus[-n * k:]
    return {"selftest": st, "slots": [st[i * k:(i + 1) * k] for i in range(n)], "pool": cpus[:-n * k]}


def fmt(cs):
    return ",".join(str(x) for x in cs)


def for_container(name):
    """The --cpuset-cpus value of a container (None: no cpuset)."""
    lay = layout()
    if not lay:
        return None
    if "-selftest-" in name:
        m = re.search(r"-selftest-s(\d+)-", name)
        return fmt(lay["slots"][(int(m.group(1)) if m else 0) % len(lay["slots"])])
    pool = lay["pool"]
    m = re.search(r"-a(\d\d)-", name)
    if m:
        n = max(1, math.ceil(float((CFG.get("cpusets") or {}).get("agent_cpus", 1))))
        i = int(m.group(1)) - 1
        return fmt(sorted({pool[(n * i + j) % len(pool)] for j in range(min(n, len(pool)))}))
    return fmt(pool)


def selftest_jobs():
    """Cores of one self-test slot (the runners' JUDGE_JOBS)."""
    lay = layout()
    return len(lay["slots"][0]) if lay else None
