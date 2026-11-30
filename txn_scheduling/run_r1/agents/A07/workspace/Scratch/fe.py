import sys, random, time
import numpy as np
sys.path.insert(0,'/app')
from txn_simulator import Workload
from workloads import WORKLOAD_1, WORKLOAD_2, WORKLOAD_3
NEG = -10**6
def build(w):
    n = w.num_txns
    L = np.array([t[0][3] if t else 1 for t in w.txns], dtype=np.int64)
    keys = {}
    for i, t in enumerate(w.txns):
        for (o, k, p, _) in t:
            keys.setdefault(k, []).append((i, o == 'w', p))
    D = np.full((n, n), NEG, dtype=np.int64)
    for k, ops in keys.items():
        for (u, wu, q) in ops:
            for (v, wv, p) in ops:
                if u != v and (wu or wv):
                    val = q - p + 1
                    if val > D[u, v]: D[u, v] = val
    return D, L
def heads(D, L, seq):
    Dp = D[np.ix_(seq, seq)].T.copy()  # Dp[i, j] = d(seq[j], seq[i])
    n = len(seq); s = np.empty(n, dtype=np.int64); s[0] = 1
    for i in range(1, n):
        m = (s[:i] + Dp[i, :i]).max()
        s[i] = m if m > 1 else 1
    return s
def tails(D, L, seq):
    # q[i] = longest from start of seq[i] to end of makespan, minus... q_i = max(L_i-1, max_{j>i} d(i,j)+q_j)
    Dp = D[np.ix_(seq, seq)]
    n = len(seq); Ls = L[seq]; q = np.empty(n, dtype=np.int64); q[n-1] = Ls[n-1]-1
    for i in range(n-2, -1, -1):
        m = (Dp[i, i+1:] + q[i+1:]).max()
        q[i] = m if m > Ls[i]-1 else Ls[i]-1
    return q
def makespan(D, L, seq):
    s = heads(D, L, seq); return int((s + L[seq] - 1).max())
def insert_all(D, L, rest, t):
    """exact makespan for inserting t at every position p=0..len(rest) of rest."""
    s = heads(D, L, rest); q = tails(D, L, rest)
    M0 = int((s + q).max())
    a = s + D[rest, t]           # head contributions from rest[j] (j<p)
    b = D[t, rest] + q           # tail contributions from rest[j] (j>=p)
    m = len(rest)
    h = np.empty(m+1, dtype=np.int64); h[0] = 1
    h[1:] = np.maximum(np.maximum.accumulate(a), 1)
    tl = np.empty(m+1, dtype=np.int64); tl[m] = L[t]-1
    tl[:m] = np.maximum(np.maximum.accumulate(b[::-1])[::-1], L[t]-1)
    return np.maximum(M0, h + tl), M0
if __name__ == '__main__':
    random.seed(1)
    for W in (WORKLOAD_1, WORKLOAD_2, WORKLOAD_3):
        w = Workload(W); D, L = build(w); n = w.num_txns; bad = 0
        for _ in range(300):
            seq = list(range(n)); random.shuffle(seq)
            if makespan(D, L, seq) != w.get_opt_seq_cost(seq): bad += 1
        for _ in range(30):
            seq = list(range(n)); random.shuffle(seq); t = seq.pop(random.randrange(n))
            vals, _ = insert_all(D, L, seq, t)
            for p in random.sample(range(n), 10):
                if vals[p] != w.get_opt_seq_cost(seq[:p]+[t]+seq[p:]): bad += 1
        t0 = time.time()
        for _ in range(200): insert_all(D, L, seq, t)
        t1 = time.time()
        for _ in range(200): w.get_opt_seq_cost(seq)
        print('bad', bad, 'insert_all ms', (t1-t0)/200*1e3, 'sim ms', (time.time()-t1)/200*1e3)
