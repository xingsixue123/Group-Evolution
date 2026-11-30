import sys, heapq, collections
sys.path.insert(0, '/app')
from txn_simulator import Workload
import workloads as Wk
def feasible(jobs, M):
    # unit jobs (release r, deadline d) on one machine; EDF
    jobs = sorted((p, M - (L - p)) for p, L in jobs)
    h = []; i = 0; t = 1
    while i < len(jobs) or h:
        if not h and jobs[i][0] > t: t = jobs[i][0]
        while i < len(jobs) and jobs[i][0] <= t: heapq.heappush(h, jobs[i][1]); i += 1
        d = heapq.heappop(h)
        if d < t: return False
        t += 1
    return True
for name in ['WORKLOAD_1', 'WORKLOAD_2', 'WORKLOAD_3']:
    wl = Workload(getattr(Wk, name)); per = collections.defaultdict(list)
    for t in range(wl.num_txns):
        for (ty, k, p, L) in wl.txns[t]:
            if ty == 'w': per[k].append((p, L))
    best = (0, None)
    for k, jobs in per.items():
        M = max(L for _, L in jobs)
        while not feasible(jobs, M): M += 1
        best = max(best, (M, k))
    print(name, 'writers-only per-key bound', best, 'longest txn', max(wl.txns[t][0][3] for t in range(wl.num_txns)))
