import sys, random, json
sys.path.insert(0, '/app')
from txn_simulator import Workload
import workloads as W

def build(wl):
    n = wl.num_txns
    L = [wl.txns[t][0][3] if wl.txns[t] else 0 for t in range(n)]
    acc = []
    for t in range(n):
        d = {}
        for (ty, k, p, _) in wl.txns[t]:
            d.setdefault(k, []).append((ty, p))
        acc.append(d)
    # w[i][j]: if i before j, S_j >= S_i + w[i][j]; None if no conflict
    w = [[None]*n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            if i == j: continue
            best = None
            for k, ops_i in acc[i].items():
                ops_j = acc[j].get(k)
                if not ops_j: continue
                for (ti, pi) in ops_i:
                    for (tj, pj) in ops_j:
                        if ti == 'w' or tj == 'w':
                            v = pi - pj + 1
                            if best is None or v > best: best = v
            w[i][j] = best
    return L, w

def cost(L, w, seq):
    S = {}
    ms = 0
    for idx, j in enumerate(seq):
        s = 1
        for i in seq[:idx]:
            if w[i][j] is not None:
                s = max(s, S[i] + w[i][j])
        S[j] = s
        ms = max(ms, s + L[j] - 1)
    return ms

if __name__ == '__main__':
    for name in ['WORKLOAD_1','WORKLOAD_2','WORKLOAD_3']:
        wl = Workload(getattr(W, name))
        L, w = build(wl)
        bad = 0
        for trial in range(300):
            seq = list(range(wl.num_txns)); random.shuffle(seq)
            if trial % 3 == 0: seq = seq[:random.randint(1, len(seq))]
            a = wl.get_opt_seq_cost(seq); b = cost(L, w, seq)
            if a != b: bad += 1
        print(name, 'mismatches', bad)
