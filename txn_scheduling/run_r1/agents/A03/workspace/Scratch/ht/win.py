import numpy as np, itertools
from ht import *
_PERMS = {}
def perms(k):
    if k not in _PERMS:
        _PERMS[k] = np.array(list(itertools.permutations(range(k))), dtype=np.int64)
    return _PERMS[k]
def window_opt(W, L, R, a, k):
    """Exactly reorder R[a:a+k]; returns (new_cost, new R) choosing best (ties: keep)."""
    n = len(R); R = list(R)
    blk = R[a:a+k]; pre = R[:a]; suf = R[a+k:]
    rest = pre + suf
    S, T, M0 = heads_tails(W, L, rest)  # M0: longest path avoiding window
    # in(u): from prefix only; heads of prefix txns in 'rest' are the S of first a entries
    Sp = S[:a]; Ts = T[a:]
    B = np.array(blk)
    if a > 0: inn = np.maximum((Sp[:, None] + W[np.ix_(pre, blk)]).max(0), 1)
    else: inn = np.ones(k, dtype=np.int64)
    if len(suf) > 0: out = np.maximum((W[np.ix_(blk, suf)] + Ts[None, :]).max(1), L[B] - 1)
    else: out = L[B] - 1
    Wb = W[np.ix_(blk, blk)]
    P = perms(k)                       # (k!, k) local indices
    s = np.empty(P.shape, dtype=np.int64)
    for t in range(k):
        u = P[:, t]
        v = inn[u]
        for r in range(t):
            v = np.maximum(v, s[:, r] + Wb[P[:, r], u])
        s[:, t] = v
    tot = (s + out[P]).max(1)
    tot = np.maximum(tot, M0)
    best = int(tot.min())
    return best, tot, P, blk, pre, suf
def window_sweep(W, L, R, k, rnd=None, accept_equal=True):
    R = list(R); n = len(R); cur = cost(W, L, R); improved = False
    starts = list(range(0, n - k + 1))
    if rnd: rnd.shuffle(starts)
    for a in starts:
        best, tot, P, blk, pre, suf = window_opt(W, L, R, a, k)
        if best < cur or (accept_equal and best == cur):
            idx = np.flatnonzero(tot == best)
            j = int(idx[rnd.randrange(len(idx))]) if rnd else int(idx[0])
            newR = pre + [blk[i] for i in P[j]] + suf
            if best < cur: improved = True
            R = newR; cur = best
    return cur, R, improved
