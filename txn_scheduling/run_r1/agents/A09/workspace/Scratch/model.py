import sys, random, json
sys.path.insert(0, '/app')
from txn_simulator import Workload
from workloads import WORKLOAD_1, WORKLOAD_2, WORKLOAD_3
WL = [WORKLOAD_1, WORKLOAD_2, WORKLOAD_3]

def pair_weights(w):
    """W[i][j] = min offset start_j - start_i if i precedes j (None if no conflict)."""
    n = w.num_txns
    ops = [[(o, k, p) for (o, k, p, L) in t] for t in w.txns]
    lens = [t[0][3] for t in w.txns]
    W = [[None]*n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            if i == j: continue
            best = None
            for (oa, ka, pa) in ops[i]:
                for (ob, kb, pb) in ops[j]:
                    if ka == kb and (oa == 'w' or ob == 'w'):
                        v = pa - pb + 1
                        if best is None or v > best: best = v
            W[i][j] = best
    return W, lens

def pair_cost(W, lens, seq):
    st = {}
    mk = 0
    for idx, j in enumerate(seq):
        s = 1
        for i in seq[:idx]:
            if W[i][j] is not None:
                s = max(s, st[i] + W[i][j])
        st[j] = s
        mk = max(mk, s + lens[j] - 1)
    return mk
if __name__ == '__main__':
    for wi, wj in enumerate(WL):
        w = Workload(wj)
        W, lens = pair_weights(w)
        bad = 0
        for t in range(300):
            seq = list(range(w.num_txns)); random.shuffle(seq)
            if pair_cost(W, lens, seq) != w.get_opt_seq_cost(seq): bad += 1
        print('workload', wi+1, 'mismatches', bad, '/300')
