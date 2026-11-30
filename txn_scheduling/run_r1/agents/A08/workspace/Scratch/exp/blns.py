import sys, json, time, math, random
sys.path.insert(0, '/app'); sys.path.insert(0, '/workspace/Scratch/exp')
from lib import _lag_matrix
import numpy as np
from txn_simulator import Workload
import workloads as W

def ht_batch(R, A, Lm1):
    """heads/tails for B orders at once. R: (B, m)."""
    B, m = R.shape
    AQ = A[R[:, :, None], R[:, None, :]]
    h = np.empty((B, m), dtype=np.int64); tl = np.empty((B, m), dtype=np.int64)
    h[:, 0] = 1
    for t in range(1, m):
        h[:, t] = np.maximum((h[:, :t] + AQ[:, :t, t]).max(1), 1)
    Lq = Lm1[R]
    tl[:, m - 1] = Lq[:, m - 1]
    for t in range(m - 2, -1, -1):
        tl[:, t] = np.maximum((AQ[:, t, t + 1:] + tl[:, t + 1:]).max(1), Lq[:, t])
    return h, tl

def run(wl, T, B, seed, kmin=3, kmax=10, temp=0.3, pseg=0.4, pcrit=0.3, migrate=0, log=False):
    rng = random.Random(seed); nrng = np.random.default_rng(seed)
    n = wl.num_txns; A, L = _lag_matrix(wl); Lm1 = L - 1
    Q = np.array([rng.sample(range(n), n) for _ in range(B)])
    H, TL = ht_batch(Q, A, Lm1); M = (H + TL).max(1)
    bi = int(M.argmin()); best_M, best_q = int(M[bi]), Q[bi].copy()
    t0 = time.time(); rounds = 0; hist = []
    rowsB = np.arange(B)[:, None]
    while time.time() - t0 < T:
        rounds += 1
        k = rng.randint(kmin, kmax)
        keep = np.ones((B, n), dtype=bool)
        for b in range(B):
            mode = rng.random()
            if mode < pseg:
                i = rng.randrange(n - k + 1); rem = range(i, i + k)
            elif mode < pseg + pcrit:
                crit = list(np.nonzero(H[b] + TL[b] >= M[b] - 1)[0]); rng.shuffle(crit)
                rem = crit[:k]
                if len(rem) < k:
                    others = [i for i in range(n) if i not in set(rem)]
                    rem = rem + rng.sample(others, k - len(rem))
            else:
                rem = rng.sample(range(n), k)
            keep[b, list(rem)] = False
        R = Q[keep].reshape(B, n - k)
        XS = Q[~keep].reshape(B, k)
        XS = np.take_along_axis(XS, nrng.random((B, k)).argsort(1), 1)
        RH, RT = ht_batch(R, A, Lm1)
        for j in range(k):
            x = XS[:, j]; m = R.shape[1]
            Mm = (RH + RT).max(1)
            Hc = np.empty((B, m + 1), dtype=np.int64); Hc[:, 0] = 1
            Hc[:, 1:] = np.maximum(np.maximum.accumulate(RH + A[R, x[:, None]], axis=1), 1)
            Tc = np.empty((B, m + 1), dtype=np.int64); Tc[:, -1] = Lm1[x]
            Tc[:, :-1] = np.maximum(np.maximum.accumulate((A[x[:, None], R] + RT)[:, ::-1], axis=1)[:, ::-1], Lm1[x][:, None])
            thr = Hc + Tc
            val = np.maximum(Mm[:, None], thr)
            key = val * (1 << 22) + thr * (1 << 11) + nrng.integers(0, 1 << 11, size=(B, m + 1))
            p = key.argmin(1)
            idx = np.arange(m + 1)[None, :]
            src = np.where(idx < p[:, None], idx, idx - 1); src[src < 0] = 0
            R2 = np.take_along_axis(R, np.minimum(src, m - 1), 1)
            R2[np.arange(B), p] = x
            R = R2
            RH, RT = ht_batch(R, A, Lm1)
        M2 = (RH + RT).max(1)
        u = nrng.random(B)
        acc = (M2 <= M) | (u < np.exp(-(M2 - M) / temp))
        Q[acc] = R[acc]; H[acc] = RH[acc]; TL[acc] = RT[acc]; M[acc] = M2[acc]
        bi = int(M.argmin())
        if M[bi] < best_M:
            best_M, best_q = int(M[bi]), Q[bi].copy(); hist.append((round(time.time() - t0), best_M))
        if migrate and rounds % migrate == 0:
            wi_ = int(M.argmax()); Q[wi_] = best_q; H[wi_], TL[wi_] = ht_batch(best_q[None, :], A, Lm1); H[wi_] = H[wi_]; M[wi_] = best_M
    return best_M, best_q, rounds, hist

if __name__ == '__main__':
    args = dict(a.split('=') for a in sys.argv[1:])
    wi = int(args.get('w', 1)) - 1
    wl = Workload([W.WORKLOAD_1, W.WORKLOAD_2, W.WORKLOAD_3][wi])
    kw = {}
    for key, cast in (('kmin', int), ('kmax', int), ('temp', float), ('pseg', float), ('pcrit', float), ('migrate', int)):
        if key in args: kw[key] = cast(args[key])
    bm, bq, rounds, hist = run(wl, float(args.get('T', 100)), int(args.get('B', 16)), int(args.get('seed', 1)), **kw)
    assert wl.get_opt_seq_cost([int(v) for v in bq]) == bm
    print(args.get('tag', ' '.join(sys.argv[1:])), 'W%d best %d rounds %d chain-iters %d' % (wi + 1, bm, rounds, rounds * int(args.get('B', 16))), hist[-3:], flush=True)
