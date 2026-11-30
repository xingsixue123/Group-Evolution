import sys, random, time, math, itertools, pickle
sys.path.insert(0, '/workspace/Scratch'); sys.path.insert(0, '/app')
import numpy as np
from ht import HT, delay_matrix, NEG

def ig_ht(h, seq, tlimit, rng, d=4, T=0.5, lb=0):
    cur = list(seq); cc = h.cost(cur); best, bc = cur[:], cc
    t0 = time.time(); it = 0
    while time.time() - t0 < tlimit and bc > lb:
        it += 1; s = cur[:]
        rem = rng.sample(s, d)
        for x in rem: s.remove(x)
        for x in rem:
            ic = h.insert_costs(s, x); c = int(ic.min()); pos = np.flatnonzero(ic == c)
            s.insert(int(pos[rng.randrange(len(pos))]), x)
        if c <= cc or rng.random() < math.exp(-(c - cc) / T):
            cur, cc = s, c
            if c < bc: best, bc = s[:], c
    return bc, best, it

PERMS = {}
def perms(w):
    if w not in PERMS: PERMS[w] = np.array(list(itertools.permutations(range(w))), np.int64)
    return PERMS[w]

def window_opt(h, seq, a, w):
    """exactly re-order seq[a:a+w]; returns (best cost, new seq)."""
    D, L = h.D, h.L; seq = list(seq); X = np.array(seq[a:a + w]); R = seq[:a] + seq[a + w:]
    s = h.heads(R); tl = h.tails(R); MR = int((s + tl).max())
    Rn = np.array(R); pre = Rn[:a]; suf = Rn[a:]
    Hin = np.ones(w, np.int64)
    if a: Hin = np.maximum(1, (s[:a, None] + D[pre][:, X]).max(0))
    Tout = L[X] - 1
    if len(suf): Tout = np.maximum(Tout, (D[X][:, suf] + tl[a:][None]).max(1))
    P = perms(w); nP = len(P); Dx = D[np.ix_(X, X)]
    H = np.empty((nP, w), np.int64)
    best = np.full(nP, MR, np.int64)
    for k in range(w):
        hk = Hin[P[:, k]].copy()
        for l in range(k):
            np.maximum(hk, H[:, l] + Dx[P[:, l], P[:, k]], out=hk)
        H[:, k] = hk
        np.maximum(best, hk + Tout[P[:, k]], out=best)
    i = int(best.argmin())
    new = R[:a] + [int(X[j]) for j in P[i]] + R[a:]
    return int(best[i]), new

if __name__ == '__main__':
    from txn_simulator import Workload
    from workloads import *
    w = Workload(WORKLOAD_1); D, L = delay_matrix(w); h = HT(D, L)
    rng = random.Random(int(sys.argv[1])); seq = list(range(100)); rng.shuffle(seq)
    bc, best, it = ig_ht(h, seq, float(sys.argv[2]), rng)
    print('IG', bc, 'iters', it, flush=True)
    pickle.dump(best, open(f'igw_{sys.argv[1]}.pkl', 'wb'))
    ww = int(sys.argv[3]); cur = best; cc = bc
    for sweep in range(3):
        t = time.time(); imp = 0
        for a in range(0, 100 - ww + 1):
            c, new = window_opt(h, cur, a, ww)
            if c < cc: cur, cc = new, c; imp += 1
            elif c == cc: cur = new
        print('sweep', sweep, 'cost', cc, 'improvements', imp, f'{time.time()-t:.1f}s', 'check', w.get_opt_seq_cost(cur), flush=True)
