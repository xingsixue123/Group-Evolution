"""Head/tail engine on the pairwise delay matrix D (D[i,j] = min start offset if i precedes j; NEG if no conflict)."""
import sys, random, time, math, itertools
sys.path.insert(0, '/workspace/Scratch'); sys.path.insert(0, '/app')
import numpy as np
NEG = -10**6

def delay_matrix(w):
    n = w.num_txns
    ops = [[(o, k, p) for (o, k, p, L) in t] for t in w.txns]
    keys = sorted({k for t in ops for (_, k, _) in t})
    kid = {k: i for i, k in enumerate(keys)}
    D = np.full((n, n), NEG, np.int64)
    # per key: positions of reads and writes per txn
    byk = {}
    for i, t in enumerate(ops):
        for (o, k, p) in t:
            byk.setdefault(k, []).append((i, p, o == 'w'))
    for k, lst in byk.items():
        for (i, pa, wa) in lst:
            for (j, pb, wb) in lst:
                if i != j and (wa or wb):
                    v = pa - pb + 1
                    if v > D[i, j]: D[i, j] = v
    L = np.array([t[0][3] if t else 0 for t in w.txns], np.int64)
    return D, L

class HT:
    def __init__(self, D, L):
        self.D = D; self.L = L
    def heads(self, seq):
        D = self.D; n = len(seq); s = np.ones(n, np.int64); seq = np.asarray(seq)
        for t in range(1, n):
            v = (s[:t] + D[seq[:t], seq[t]]).max()
            if v > 1: s[t] = v
        return s
    def tails(self, seq):
        D = self.D; n = len(seq); seq = np.asarray(seq); tl = self.L[seq] - 1
        for t in range(n - 2, -1, -1):
            v = (D[seq[t], seq[t + 1:]] + tl[t + 1:]).max()
            if v > tl[t]: tl[t] = v
        return tl
    def cost(self, seq):
        s = self.heads(seq); return int((s + self.L[np.asarray(seq)] - 1).max())
    def insert_costs(self, seq, x, s=None, tl=None):
        """cost of inserting x at each position p=0..m."""
        seq = np.asarray(seq); m = len(seq)
        if s is None: s = self.heads(seq)
        if tl is None: tl = self.tails(seq)
        MR = int((s + tl).max()) if m else 0
        pre = np.empty(m + 1, np.int64); pre[0] = 1
        if m:
            pre[1:] = np.maximum.accumulate(s + self.D[seq, x]); np.maximum(pre, 1, out=pre)
        suf = np.empty(m + 1, np.int64); suf[m] = self.L[x] - 1
        if m:
            suf[:m] = np.maximum.accumulate((self.D[x, seq] + tl)[::-1])[::-1]
            np.maximum(suf, self.L[x] - 1, out=suf)
        return np.maximum(MR, pre + suf)

if __name__ == '__main__':
    from txn_simulator import Workload
    from workloads import *
    for wj in (WORKLOAD_1, WORKLOAD_2, WORKLOAD_3):
        w = Workload(wj); D, L = delay_matrix(w); h = HT(D, L); bad = 0
        for _ in range(100):
            sq = list(range(w.num_txns)); random.shuffle(sq)
            if h.cost(sq) != w.get_opt_seq_cost(sq): bad += 1
            x = sq.pop(); ic = h.insert_costs(sq, x)
            for p in random.sample(range(len(sq) + 1), 5):
                if ic[p] != w.get_opt_seq_cost(sq[:p] + [x] + sq[p:]): bad += 1
        t = time.time()
        for _ in range(100): sq2 = sq; s = h.heads(sq2); tl = h.tails(sq2); h.insert_costs(sq2, x, s, tl)
        print('bad', bad, 'ms per heads+tails+insert', (time.time() - t) * 10)
