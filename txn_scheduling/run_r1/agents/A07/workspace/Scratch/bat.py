import sys, random, time, math
import numpy as np
sys.path.insert(0, '/app'); sys.path.insert(0, '/workspace/Cand/v1')
import initial_program as C
from txn_simulator import Workload
from workloads import WORKLOAD_1, WORKLOAD_2, WORKLOAD_3

def heads_tails_b(D, L, S):
    """S: B x m int array of orders. returns heads, tails (B x m)."""
    B, m = S.shape
    Dp = D[S[:, :, None], S[:, None, :]]          # Dp[b,i,j] = D[S_bi, S_bj]
    DT = Dp.transpose(0, 2, 1).copy()               # DT[b,i,j] = D[S_bj, S_bi]
    s = np.empty((B, m), dtype=np.int64); s[:, 0] = 1
    for i in range(1, m):
        v = (s[:, :i] + DT[:, i, :i]).max(axis=1)
        s[:, i] = np.maximum(v, 1)
    Lm = L[S] - 1
    q = np.empty((B, m), dtype=np.int64); q[:, m-1] = Lm[:, m-1]
    for i in range(m-2, -1, -1):
        v = (Dp[:, i, i+1:] + q[:, i+1:]).max(axis=1)
        q[:, i] = np.maximum(v, Lm[:, i])
    return s, q

def insert_all_b(D, L, S, T):
    """S: B x m orders, T: B txns to insert. returns vals, thr: B x (m+1)."""
    B, m = S.shape
    s, q = heads_tails_b(D, L, S)
    m0 = (s + q).max(axis=1)
    a = s + D[S, T[:, None]]
    b = D[T[:, None], S] + q
    h = np.empty((B, m+1), dtype=np.int64); h[:, 0] = 1
    h[:, 1:] = np.maximum(np.maximum.accumulate(a, axis=1), 1)
    Lt = (L[T] - 1)[:, None]
    tl = np.empty((B, m+1), dtype=np.int64); tl[:, m] = Lt[:, 0]
    tl[:, :m] = np.maximum(np.maximum.accumulate(b[:, ::-1], axis=1)[:, ::-1], Lt)
    thr = h + tl
    return np.maximum(m0[:, None], thr), thr

def big(D, L, seq, cur, secs, rng, kmin, kmax, temp, lb, B, nrng):
    n = len(seq); best, bseq = cur, seq[:]; t0 = time.time(); it = 0; hist = []
    seq = np.array(seq)
    while time.time() - t0 < secs and best > lb:
        it += 1
        k = rng.randint(kmin, kmax)
        # B random removal sets
        keys = nrng.random((B, n))
        idx = np.argsort(keys, axis=1)
        remidx = np.sort(idx[:, :k], axis=1); keepidx = np.sort(idx[:, k:], axis=1)
        S = seq[keepidx]; R = seq[remidx]
        R = R[np.arange(B)[:, None], nrng.random((B, k)).argsort(axis=1)]
        for j in range(k):
            T = R[:, j]
            vals, thr = insert_all_b(D, L, S, T)
            key = vals * 4096 + thr
            key = key + nrng.random(key.shape)  # random tie-break
            p = key.argmin(axis=1)
            m = S.shape[1]
            NS = np.empty((B, m+1), dtype=np.int64)
            ar = np.arange(m+1)[None, :]
            pos = p[:, None]
            # build new arrays: positions < p keep S, == p T, > p S shifted
            src = np.where(ar < pos, ar, ar - 1); src = np.clip(src, 0, m-1)
            NS = S[np.arange(B)[:, None], src]
            NS[np.arange(B), p] = T
            S = NS
        c = vals[np.arange(B), p]
        bi = int(np.argmin(c + nrng.random(B))); cb = int(c[bi])
        if cb <= cur or rng.random() < math.exp((cur - cb) / temp):
            seq = S[bi].copy(); cur = cb
            if cb < best: best, bseq = cb, seq.tolist(); hist.append((round(time.time()-t0), cb))
    return best, bseq, it, hist

if __name__ == '__main__':
    W = {'1': WORKLOAD_1, '2': WORKLOAD_2, '3': WORKLOAD_3}[sys.argv[1]]
    secs, seed, B, T = float(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), float(sys.argv[5])
    kmin, kmax = int(sys.argv[6]), int(sys.argv[7])
    rng = random.Random(seed); nrng = np.random.default_rng(seed)
    w = Workload(W); D, L, lb = C._delay_matrix(w); n = w.num_txns
    # verify batch insert vs sequential
    S = np.array([rng.sample(range(n), n - 1) for _ in range(3)])
    TT = np.array([[x for x in range(n) if x not in set(r)][0] for r in S])
    v, th = insert_all_b(D, L, S, TT)
    for b in range(3):
        v1, t1 = C._insert_all(D, L, S[b].tolist(), int(TT[b])); assert (v1 == v[b]).all() and (t1 == th[b]).all()
    seq = C._construct(D, L, n, rng); cur = C._makespan(D, L, seq)
    b, bs, it, hist = big(D, L, seq, cur, secs, rng, kmin, kmax, T, lb, B, nrng)
    assert w.get_opt_seq_cost(bs) == b
    print(sys.argv[1:], 'big', b, 'it', it, 'attempts', it * B, hist[-4:])
