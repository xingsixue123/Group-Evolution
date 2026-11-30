"""CPU sets of the solver track's containers.

The official public runners of mr, qbf and maxcut pin instance i to core `i % jobs` with `taskset -c`. A container
limited only by `--cpus` still sees every host core, so every container's self-test would land on host cores 0, 1,
... and contend there. Here each solver-track container gets a fixed `--cpuset-cpus`, and the image's `taskset`
wrapper (image/docker/taskset) maps the runner's core index onto the container's own cores.

Layout (config "cpusets", solver tasks only; the total compute is unchanged):
- the public self-test queue (container names containing "-selftest-"): the last `selftest_cpus` host cores, used by
  nothing else (the task's official development container size: 4 cores, maxcut 16);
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
    k = int(c.get("selftest_cpus", 4))
    if k >= len(cpus):
        k = max(1, len(cpus) // 2)
    return {"selftest": cpus[-k:], "pool": cpus[:-k]}


def fmt(cs):
    return ",".join(str(x) for x in cs)


def for_container(name):
    """The --cpuset-cpus value of a container (None: no cpuset)."""
    lay = layout()
    if not lay:
        return None
    if "-selftest-" in name:
        return fmt(lay["selftest"])
    pool = lay["pool"]
    m = re.search(r"-a(\d\d)-", name)
    if m:
        n = max(1, math.ceil(float((CFG.get("cpusets") or {}).get("agent_cpus", 2))))
        i = int(m.group(1)) - 1
        return fmt(sorted({pool[(n * i + j) % len(pool)] for j in range(min(n, len(pool)))}))
    return fmt(pool)


def selftest_jobs():
    lay = layout()
    return len(lay["selftest"]) if lay else None
