import sys, math, random, time
import numpy as np
sys.path.insert(0, '/app'); sys.path.insert(0, '/workspace/Scratch/c1')
import initial_program as P
from txn_simulator import Workload
from workloads import WORKLOAD_1, WORKLOAD_2, WORKLOAD_3
NEG = -10**6

class K:
    def __init__(self, txns, nk):
        self.txns, self.nk, self.n = txns, nk, len(txns)
        n = self.n
        D = np.full((n, n), NEG, dtype=np.int64)
        ops = []
        for rd, wr, L in txns:
            d = {}
            for k, p in rd: d.setdefault(k, []).append((p, False))
            for k, p in wr: d.setdefault(k, []).append((p, True))
            ops.append(d)
        for i in range(n):
            for j in range(n):
                if i == j: continue
                b = NEG
                for k, li in ops[i].items():
                    lj = ops[j].get(k)
                    if lj is None: continue
                    for p, wi in li:
                        for q, wj in lj:
                            if (wi or wj) and p - q + 1 > b: b = p - q + 1
                D[i, j] = b
        self.D = D
        self.L = np.array([t[2] for t in txns], dtype=np.int64)
    def heads(self, seq):
        """S (1-based start) per position, and makespan."""
        txns = self.txns; A = [-1] * self.nk; W = [-1] * self.nk; ms = 0; H = []
        for j in seq:
            rd, wr, L = txns[j]; s = 0
            for k, p in rd:
                v = W[k] - p
                if v >= s: s = v + 1
            for k, p in wr:
                v = A[k] - p
                if v >= s: s = v + 1
            for k, p in rd:
                t = s + p
                if t > A[k]: A[k] = t
            for k, p in wr:
                t = s + p
                if t > A[k]: A[k] = t
                if t > W[k]: W[k] = t
            H.append(s + 1)
            if s + L > ms: ms = s + L
        return H, ms
    def tails(self, seq):
        """q per position: longest path from the start of txn to the makespan end, minus... defined so that
        makespan = max(S_j + q_j) with q_j >= L_j - 1."""
        txns = self.txns; BA = [NEG] * self.nk; BW = [NEG] * self.nk; Q = [0] * len(seq)
        for pos in range(len(seq) - 1, -1, -1):
            rd, wr, L = txns[seq[pos]]
            q = L - 1
            # D[j,k] = (p_j+1) - (p_k+1) + 1 = p_j - p_k + 1 (0-based offsets); q_j >= D[j,k] + q_k
            for k, p in rd:
                v = p + 1 + BW[k]
                if v > q: q = v
            for k, p in wr:
                v = p + 1 + BA[k]
                if v > q: q = v
            Q[pos] = q
            for k, p in rd:
                v = q - p
                if v > BA[k]: BA[k] = v
            for k, p in wr:
                v = q - p
                if v > BA[k]: BA[k] = v
                if v > BW[k]: BW[k] = v
        return Q
    def scan(self, seq, t):
        """seq without t -> (seq', costs[r] for inserting t at gap r = 0..n-1)."""
        s2 = [x for x in seq if x != t]
        H, ms = self.heads(s2); Q = self.tails(s2)
        idx = np.array(s2)
        a = np.array(H, dtype=np.int64) + self.D[idx, t]
        pre = np.empty(len(s2) + 1, dtype=np.int64); pre[0] = 1
        np.maximum.accumulate(np.maximum(a, 1), out=pre[1:]) if len(s2) else None
        pre[1:] = np.maximum(pre[1:], 1)
        b = self.D[t, idx] + np.array(Q, dtype=np.int64)
        suf = np.empty(len(s2) + 1, dtype=np.int64); suf[-1] = self.L[t] - 1
        suf[:-1] = np.maximum(np.maximum.accumulate(b[::-1])[::-1], self.L[t] - 1)
        costs = np.maximum(pre + suf, ms)
        return s2, costs

def load(w):
    wl = Workload({'1': WORKLOAD_1, '2': WORKLOAD_2, '3': WORKLOAD_3}[w])
    txns, nk = P._compile(wl)
    return wl, txns, nk

if __name__ == '__main__':
    for w in '123':
        wl, txns, nk = load(w); k = K(txns, nk); bad = 0
        for _ in range(30):
            seq = list(range(100)); random.shuffle(seq); t = random.randrange(100)
            s2, costs = k.scan(seq, t)
            H, ms = k.heads(seq); Q = k.tails(seq)
            assert ms == max(h + q for h, q in zip(H, Q)), (ms, max(h + q for h, q in zip(H, Q)))
            for r in range(len(s2) + 1):
                s3 = s2[:r] + [t] + s2[r:]
                if wl.get_opt_seq_cost(s3) != costs[r]: bad += 1
        print('W' + w, 'mismatches', bad)
        t0 = time.time()
        for _ in range(200): k.scan(seq, random.randrange(100))
        print('scan ms', (time.time() - t0) / 200 * 1000)
