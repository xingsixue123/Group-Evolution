import sys, random, json
sys.path.insert(0, '/app')
from txn_simulator import Workload
from workloads import WORKLOAD_1, WORKLOAD_2, WORKLOAD_3
WLS = [WORKLOAD_1, WORKLOAD_2, WORKLOAD_3]

def build(w):
    n = w.num_txns
    L = [t[0][3] if t else 0 for t in w.txns]
    # lag[i][j]: if i before j, s_j >= s_i + lag[i][j]; None if no conflict
    lag = [[None]*n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            if i == j: continue
            best = None
            for (oi, ki, pi, _) in w.txns[i]:
                for (oj, kj, pj, _) in w.txns[j]:
                    if ki == kj and (oi == 'w' or oj == 'w'):
                        d = pi - pj + 1
                        if best is None or d > best: best = d
            lag[i][j] = best
    return L, lag

def asap(seq, L, lag):
    s = {}
    mk = 0
    done = []
    for j in seq:
        st = 1
        for i in done:
            d = lag[i][j]
            if d is not None and s[i] + d > st: st = s[i] + d
        s[j] = st; done.append(j)
        mk = max(mk, st + L[j] - 1)
    return mk
