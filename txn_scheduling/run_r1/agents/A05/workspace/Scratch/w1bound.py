import sys, collections, itertools
sys.path.insert(0, '/app'); sys.path.insert(0, '/workspace/Scratch')
from txn_simulator import Workload
import workloads as W
from model import build
import numpy as np

def hungarian(C):
    # min-cost perfect assignment, C square numpy array; returns cost, assignment
    n = len(C); INF = float('inf')
    u = [0.0]*(n+1); v = [0.0]*(n+1); p = [0]*(n+1); way = [0]*(n+1)
    for i in range(1, n+1):
        p[0] = i; j0 = 0; minv = [INF]*(n+1); used = [False]*(n+1)
        while True:
            used[j0] = True; i0 = p[j0]; delta = INF; j1 = 0
            for j in range(1, n+1):
                if not used[j]:
                    cur = C[i0-1][j-1] - u[i0] - v[j]
                    if cur < minv[j]: minv[j] = cur; way[j] = j0
                    if minv[j] < delta: delta = minv[j]; j1 = j
            for j in range(n+1):
                if used[j]: u[p[j]] += delta; v[j] -= delta
                else: minv[j] -= delta
            j0 = j1
            if p[j0] == 0: break
        while True:
            j1 = way[j0]; p[j0] = p[j1]; j0 = j1
            if j0 == 0: break
    a = [0]*n
    for j in range(1, n+1): a[p[j]-1] = j-1
    return sum(C[i][a[i]] for i in range(n)), a

for name in ['WORKLOAD_1']:
    wl = Workload(getattr(W, name)); n = wl.num_txns
    L, w = build(wl)
    nc = sum(1 for i in range(n) for j in range(i+1, n) if w[i][j] is None)
    vals = [w[i][j] for i in range(n) for j in range(n) if i != j and w[i][j] is not None]
    print(name, 'non-conflicting pairs', nc, 'of', n*(n-1)//2, 'w dist', sorted(collections.Counter(vals).items()))
    if name == 'WORKLOAD_1':
        # nonconflicting pairs
        bad = [(i, j) for i in range(n) for j in range(i+1, n) if w[i][j] is None]
        print('  nonconflict pairs', bad[:20])
        deg = collections.Counter(x for e in bad for x in e)
        # greedy remove vertices to get a clique
        removed = set(); E = set(bad)
        while E:
            d = collections.Counter(x for e in E for x in e); v = d.most_common(1)[0][0]
            removed.add(v); E = {e for e in E if v not in e}
        C_nodes = [t for t in range(n) if t not in removed]
        m = len(C_nodes); print('  clique size', m, 'removed', sorted(removed))
        # path assignment: nodes + dummy; edge i->j cost w; dummy->i cost 0 (start at S=1), i->dummy cost L_i - 1 + 1
        BIG = 10**6
        C = np.zeros((m+1, m+1))
        for a, i in enumerate(C_nodes):
            for b, j in enumerate(C_nodes):
                C[a][b] = BIG if a == b else w[i][j]
            C[a][m] = L[i]  # end: S_last + L - 1, plus the 1 of S_first
            C[m][a] = 0
        C[m][m] = BIG
        val, asg = hungarian(C.tolist())
        print('  assignment LB on clique (makespan >=):', val)
        rowmin = [min(w[i][j] for j in C_nodes if j != i) for i in C_nodes]
        print('  sum rowmin-ish', sum(sorted(rowmin)[1:]) + 16)
