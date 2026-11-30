import sys, time
sys.path.insert(0, '/workspace/Scratch'); sys.path.insert(0, '/app')
import numpy as np
from core import Fast

def beam2(f, B, lam=1.0, mu=0.0, seed=0):
    rng = np.random.default_rng(seed)
    n, nk = f.n, f.nk
    K, P, Wr, V, L = f.K, f.P, f.Wr, f.V, f.Ln
    m = K.shape[1]
    # per txn per key counts of writes / reads ; static min tails
    WC = np.zeros((n, nk), np.int64); RC = np.zeros((n, nk), np.int64)
    tailw = np.full(nk, 10**6); tailr = np.full(nk, 10**6); headw = np.zeros(nk, np.int64)
    for i in range(n):
        for j in range(m):
            if not V[i, j]: continue
            k = K[i, j]
            if Wr[i, j]:
                WC[i, k] += 1; tailw[k] = min(tailw[k], L[i] - P[i, j]); headw[k] = max(headw[k], 0)
            else:
                RC[i, k] += 1; tailr[k] = min(tailr[k], L[i] - P[i, j])
    tailw[tailw > 10**5] = 0; tailr[tailr > 10**5] = 0
    minpw = np.full(nk, 10**6)
    for i in range(n):
        for j in range(m):
            if V[i, j] and Wr[i, j]: minpw[K[i, j]] = min(minpw[K[i, j]], P[i, j])
    minpw[minpw > 10**5] = 1
    zob = rng.integers(1, 2**62, size=n, dtype=np.int64)
    NEG = -10**6
    LA = np.full((1, nk), NEG, np.int64); LW = LA.copy()
    NW = WC.sum(0)[None].copy(); NR = RC.sum(0)[None].copy()
    mk = np.zeros(1, np.int64); used = np.zeros((1, n), bool); H = np.zeros(1, np.int64)
    seqs = np.zeros((1, 0), np.int64)
    def lbk(LA, LW, NW, NR):
        a = np.where(NW > 0, np.maximum(LA + 1, minpw) + NW - 1 + tailw, NEG)
        b = np.where(NR > 0, LW + 1 + tailr, NEG)
        return np.maximum(a, b)
    for step in range(n):
        nb = LA.shape[0]
        la = LA[:, K]; lw = LW[:, K]
        req = np.where(Wr[None], la, lw) - P[None] + 2
        req = np.where(V[None], req, 1)
        s = np.maximum(1, req.max(2))                 # (nb, n)
        nmk = np.maximum(mk[:, None], s + L[None] - 1)
        LBold = lbk(LA, LW, NW, NR)                   # (nb, nk)
        rowmax = LBold.max(1)
        # new LA at the txn's keys: times = s + P - 1
        tm = s[:, :, None] + P[None] - 1             # (nb, n, m)
        nla = np.where(V[None], np.maximum(la, tm), la)
        nlw = np.where(V[None] & Wr[None], np.maximum(lw, tm), lw)
        # NW after placing j at j's keys
        nw = NW[:, K] - WC[np.arange(n)[:, None], K][None]
        nr = NR[:, K] - RC[np.arange(n)[:, None], K][None]
        a = np.where(nw > 0, np.maximum(nla + 1, minpw[K][None]) + nw - 1 + tailw[K][None], NEG)
        b = np.where(nr > 0, nlw + 1 + tailr[K][None], NEG)
        lbj = np.where(V[None], np.maximum(a, b), NEG).max(2)
        score = np.maximum(nmk, np.maximum(rowmax[:, None], lbj)).astype(float)
        grow = (np.where(V[None], nla - np.maximum(la, 0), 0)).sum(2)
        score = score + lam * s / 1000.0 + mu * grow
        score[used] = np.inf
        flat = score.ravel(); hh = (H[:, None] ^ zob[None]).ravel()
        order = np.argsort(flat, kind='stable')
        order = order[np.isfinite(flat[order])]
        _, first = np.unique(hh[order], return_index=True)
        keep = order[np.sort(first)][:B]
        bi, tj = np.divmod(keep, n)
        nLA = LA[bi].copy(); nLW = LW[bi].copy()
        st = s[bi, tj]
        for col in range(m):
            v = V[tj, col]; r = np.flatnonzero(v); kk = K[tj[r], col]; t = st[r] + P[tj[r], col] - 1
            np.maximum.at(nLA, (r, kk), t)
            w_ = r[Wr[tj[r], col]]
            if len(w_):
                np.maximum.at(nLW, (w_, K[tj[w_], col]), st[w_] + P[tj[w_], col] - 1)
        LA, LW = nLA, nLW
        NW = NW[bi] - WC[tj]; NR = NR[bi] - RC[tj]
        mk = nmk[bi, tj]; H = H[bi] ^ zob[tj]
        used = used[bi].copy(); used[np.arange(len(bi)), tj] = True
        seqs = np.concatenate([seqs[bi], tj[:, None]], 1)
    b = int(np.argmin(mk))
    return int(mk[b]), [int(x) for x in seqs[b]]

if __name__ == '__main__':
    from txn_simulator import Workload
    from workloads import *
    wi = int(sys.argv[1]); B = int(sys.argv[2]); lam = float(sys.argv[3]); mu = float(sys.argv[4])
    w = Workload([WORKLOAD_1, WORKLOAD_2, WORKLOAD_3][wi]); f = Fast(w)
    t = time.time(); mk, seq = beam2(f, B, lam, mu)
    print('W', wi + 1, 'B', B, 'lam', lam, 'mu', mu, 'beam', mk, 'sim', w.get_opt_seq_cost(seq), f'{time.time()-t:.1f}s', flush=True)
