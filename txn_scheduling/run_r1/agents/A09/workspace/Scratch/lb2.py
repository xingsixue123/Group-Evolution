import sys, json, collections
sys.path.insert(0, '/workspace/Scratch'); sys.path.insert(0, '/app')
from model import *
import numpy as np
# W2 warehouse bound
d = list(json.loads(WORKLOAD_2).values())
shorts = collections.Counter(t.split()[0] for t in d if len(t.split()) == 5)
longs = collections.Counter(t.split()[0] for t in d if len(t.split()) == 21)
print('W2 shorts per W', shorts, 'longs per W', longs)
print('W2 LB 2n+3 =', max(2*v+3 for v in shorts.values()))
D_long = collections.Counter(t.split()[1] for t in d if len(t.split()) == 21)
print('W2 max longs per D', D_long.most_common(3))
# W3 per-key write bound
d3 = list(json.loads(WORKLOAD_3).values())
wc = collections.Counter(t.split()[-1] for t in d3)
rc = collections.Counter(t.split()[0] for t in d3)
print('W3 writes per key', sorted(wc.items(), key=lambda x: int(x[0][2:])))
print('W3 reads per key', sorted(rc.items(), key=lambda x: int(x[0][2:])))
print('W3 LB 8+max writes =', 8 + max(wc.values()))

def hungarian(C):
    # min-cost assignment, C square numpy; returns cost, assignment row->col
    n = C.shape[0]; INF = 1e18
    u = np.zeros(n+1); v = np.zeros(n+1); p = np.zeros(n+1, dtype=int); way = np.zeros(n+1, dtype=int)
    for i in range(1, n+1):
        p[0] = i; j0 = 0
        minv = np.full(n+1, INF); used = np.zeros(n+1, dtype=bool)
        while True:
            used[j0] = True; i0 = p[j0]
            cur = C[i0-1, :] - u[i0] - v[1:]
            free = ~used[1:]
            upd = free & (cur < minv[1:])
            minv[1:][upd] = cur[upd]; way[1:][upd] = j0
            cand = np.where(free, minv[1:], INF)
            j1 = int(np.argmin(cand)) + 1; delta = cand[j1-1]
            u[p[used]] += delta; v[used] -= delta
            minv[1:][free] -= delta
            j0 = j1
            if p[j0] == 0: break
        while True:
            j1 = way[j0]; p[j0] = p[j1]; j0 = j1
            if j0 == 0: break
    ass = [0]*n
    for j in range(1, n+1): ass[p[j]-1] = j-1
    return sum(C[i, ass[i]] for i in range(n)), ass

w = Workload(WORKLOAD_1); n = w.num_txns
W, lens = pair_weights(w)
C = np.zeros((n+1, n+1))
for i in range(n):
    for j in range(n):
        C[i, j] = W[i][j] if i != j else 1e6
C[n, n] = 1e6  # dummy node n: to/from cost 0
cost, ass = hungarian(C)
# count subtours
seen = set(); cycles = 0
for s in range(n+1):
    if s in seen: continue
    cycles += 1; x = s
    while x not in seen: seen.add(x); x = ass[x]
print('W1 AP bound: 16 +', cost, '=', 16 + cost, 'subtours', cycles)
np.save('/workspace/Scratch/W1_weights.npy', C)
