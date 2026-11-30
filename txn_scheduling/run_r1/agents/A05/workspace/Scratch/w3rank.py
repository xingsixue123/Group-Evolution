import sys, random, time, itertools
sys.path.insert(0, '/app'); sys.path.insert(0, '/workspace/Scratch')
import numpy as np
from txn_simulator import Workload
import workloads as Wk
exec(open('/workspace/Scratch/c1/block.py').read().split('def get_best_schedule')[0])
wl = Workload(Wk.WORKLOAD_3); n = wl.num_txns; W, L, acc = _build(wl)
first = [wl.txns[t][0][1] for t in range(n)]; last = [wl.txns[t][-1][1] for t in range(n)]
keys = sorted(set(first) | set(last))
def order_from(rank, rng):
    l1 = [t for t in range(n) if rank[first[t]] < rank[last[t]]]
    l2 = [t for t in range(n) if rank[first[t]] >= rank[last[t]]]
    rng.shuffle(l1); rng.shuffle(l2)
    l1.sort(key=lambda t: -rank[first[t]]); l2.sort(key=lambda t: rank[first[t]])
    return l1 + l2
rng = random.Random(0)
res = []
for rep in range(20):
    perm = keys[:]; rng.shuffle(perm); rank = {k: i for i, k in enumerate(perm)}
    seq = order_from(rank, rng); c = _cost(seq, W, L)
    improved = True
    while improved:
        improved = False
        for a, b in itertools.combinations(keys, 2):
            r2 = dict(rank); r2[a], r2[b] = r2[b], r2[a]
            best_c = min(_cost(order_from(r2, rng), W, L) for _ in range(3))
            if best_c < c: c, rank, improved = best_c, r2, True
    res.append(c)
print('rank-layer hill climb results', sorted(res))
