"""CPU sets of the solver track's containers (parallel self-test slots;
maxcut test threads).

maxcut (config "testpool" present): the host's threads are split by physical core.
- Test threads: config testpool.pairs (CPU k and its hyperthread sibling k+12). Only test runs use them, and
  testpool.py pins every test run to one of them itself (container names "...-test-c<cpu>-..."); they never come
  through this module.
- Everything else: config testpool.infra_cpus (agents' main, side and helper sessions, gate builds, merge re-gates,
  draft builds, candidate image builds of the test pool, the proxies). Agent containers keep their --cpus and
  --memory caps (sandbox.py).

Older layout (no "testpool"; config "cpusets" and "check_slots"; kept for reference, not used by maxcut):
- the public self-test slots: `check_slots` slots of `selftest_cpus` cores each, taken from the last host cores and
  used by nothing else ("...-selftest-s<i>-..." containers on slot i's cores);
- each agent's containers (names containing "-aNN-"): `agent_cpus` cores taken round-robin from the remaining cores;
- everything else (gate builds, merges): all remaining cores.
"""
import math, os, re

from common import CFG


def infra_cpus():
    """maxcut: the infra CPU list, or None when the config has no test pool."""
    tp = CFG.get("testpool")
    if not tp:
        return None
    return [int(x) for x in tp["infra_cpus"]]


def layout():
    if infra_cpus() is not None:
        return {"selftest": [], "slots": [], "pool": infra_cpus()}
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
    infra = infra_cpus()
    if infra is not None:          # maxcut: every non-test container runs on the infra threads
        return fmt(infra)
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
    """Cores of one self-test slot (the runners' JUDGE_JOBS); None in maxcut (no self-test slots)."""
    if infra_cpus() is not None:
        return None
    lay = layout()
    return len(lay["slots"][0]) if lay else None
