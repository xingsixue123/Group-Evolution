import sys, json, random
sys.path.insert(0, '/app')
from txn_simulator import Workload
from workloads import WORKLOAD_1, WORKLOAD_2, WORKLOAD_3
import numpy as np
NEG = -10**6

def build(wl):
    n = wl.num_txns
    L = [wl.txns[i][0][3] if wl.txns[i] else 1 for i in range(n)]
    D = np.full((n, n), NEG, dtype=np.int64)
    for i in range(n):
        for j in range(n):
            if i == j: continue
            best = NEG
            for (oi, ki, pi, _) in wl.txns[i]:
                for (oj, kj, pj, _) in wl.txns[j]:
                    if ki == kj and (oi == 'w' or oj == 'w'):
                        best = max(best, pi - pj + 1)
            D[i, j] = best
    return L, D

def cost(seq, L, D):
    S = {}
    ms = 0
    placed = []
    for j in seq:
        s = 1
        for i in placed:
            v = S[i] + D[i, j]
            if v > s: s = v
        S[j] = s; placed.append(j)
        ms = max(ms, s + L[j] - 1)
    return ms

if __name__ == '__main__':
    for W in (WORKLOAD_1, WORKLOAD_2, WORKLOAD_3):
        wl = Workload(W); L, D = build(wl)
        bad = 0
        for t in range(300):
            seq = list(range(wl.num_txns)); random.shuffle(seq)
            k = random.randint(1, wl.num_txns); seq = seq[:k] if t % 3 == 0 else seq
            if cost(seq, L, D) != wl.get_opt_seq_cost(seq): bad += 1
        print('mismatches', bad)
