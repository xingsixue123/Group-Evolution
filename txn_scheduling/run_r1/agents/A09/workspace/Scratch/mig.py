import sys, random, time, math, pickle
sys.path.insert(0, '/workspace/Scratch'); sys.path.insert(0, '/app')
import numpy as np
from multi import insert_b, heads_b
from ht import delay_matrix

def insert_rows(rest, X, p):
    R, m = rest.shape
    idx = np.arange(m + 1)[None, :]
    src = idx - (idx > p[:, None])
    src = np.minimum(src, m - 1)
    new = np.take_along_axis(rest, src, axis=1)
    new[np.arange(R), p] = X
    return new

def construct_b(D, L, R, n, nrng):
    orders = np.array([nrng.permutation(n) for _ in range(R)])
    S = orders[:, :1]
    for j in range(1, n):
        X = orders[:, j]
        vals, thr = insert_b(D, L, S, X)
        key = (vals * 4096 + thr).astype(np.float64) + nrng.random(vals.shape)
        p = key.argmin(1)
        S = insert_rows(S, X, p)
    s, _ = heads_b(D, S)
    return S, (s + L[S] - 1).max(1)

def mig(D, L, R, tlimit, seed=0, kmin=4, kmax=10, T=0.35, sel_every=0, log=False, init=None):
    nrng = np.random.default_rng(seed); n = D.shape[0]
    t0 = time.time()
    if init is None:
        cur, cc = construct_b(D, L, R, n, nrng)
    else:
        cur, cc = init
    best = int(cc.min()); bseq = cur[int(cc.argmin())].copy(); it = 0
    ar = np.arange(R)
    while time.time() - t0 < tlimit:
        it += 1
        k = int(nrng.integers(kmin, kmax + 1))
        keys = nrng.random((R, n))
        rempos = np.argsort(keys, axis=1)[:, :k]
        mask = np.zeros((R, n), bool); mask[ar[:, None], rempos] = True
        out = cur[mask].reshape(R, k)
        out = np.take_along_axis(out, np.argsort(nrng.random((R, k)), 1), 1)
        rest = cur[~mask].reshape(R, n - k)
        for j in range(k):
            vals, thr = insert_b(D, L, rest, out[:, j])
            key = (vals * 4096 + thr).astype(np.float64) + nrng.random(vals.shape)
            p = key.argmin(1)
            c = vals[ar, p]
            rest = insert_rows(rest, out[:, j], p)
        acc = (c <= cc) | (nrng.random(R) < np.exp(np.minimum(0, (cc - c)) / T))
        cur[acc] = rest[acc]; cc[acc] = c[acc]
        if cc.min() < best:
            best = int(cc.min()); bseq = cur[int(cc.argmin())].copy()
            if log: print(f'{time.time()-t0:.1f}s it {it} best {best}', flush=True)
        if sel_every and it % sel_every == 0:
            order = np.argsort(cc + nrng.random(R) * 0.5)
            nrep = R // 4
            cur[order[-nrep:]] = cur[order[:nrep]]; cc[order[-nrep:]] = cc[order[:nrep]]
    return best, bseq, it

if __name__ == '__main__':
    from txn_simulator import Workload
    from workloads import *
    wi, R, tl, sd, sel = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5])
    w = Workload([WORKLOAD_1, WORKLOAD_2, WORKLOAD_3][wi]); D, L = delay_matrix(w)
    best, bseq, it = mig(D, L, R, tl, seed=sd, sel_every=sel, log=False)
    print('W', wi + 1, 'R', R, 'sel', sel, 'seed', sd, 'best', best, 'iters', it, 'check', w.get_opt_seq_cost([int(x) for x in bseq]), flush=True)
    pickle.dump([int(x) for x in bseq], open(f'mig_{wi}_{R}_{sd}_{sel}.pkl', 'wb'))
