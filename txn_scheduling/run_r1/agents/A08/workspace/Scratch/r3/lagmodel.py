import numpy as np
NEG = -10**6

def lag_matrix(P):
    """A[i,j] = min s_j - s_i if i is before j (NEG if no conflict)."""
    n, K = P.n, P.K
    # per key: list of (txn, isw, off)
    A = np.full((n, n), NEG, dtype=np.int64)
    byk = [[] for _ in range(K)]
    for i, lst in enumerate(P.ops):
        for (k, w, o) in lst: byk[k].append((i, w, o))
    for k in range(K):
        acc = byk[k]
        if len(acc) < 2: continue
        ti = np.array([a[0] for a in acc]); tw = np.array([a[1] for a in acc]); to = np.array([a[2] for a in acc])
        conf = (tw[:, None] | tw[None, :]) & (ti[:, None] != ti[None, :])
        val = np.where(conf, to[:, None] - to[None, :] + 1, NEG)
        np.maximum.at(A, (np.repeat(ti, len(ti)), np.tile(ti, len(ti))), val.ravel())
    np.fill_diagonal(A, NEG)
    return A

def heads_tails(q, A, Lm1):
    """q: np int array sequence. Returns heads (starts) and tails (longest path from node incl. its L-1)."""
    n = len(q)
    AQ = A[np.ix_(q, q)]
    h = np.empty(n, dtype=np.int64); tl = np.empty(n, dtype=np.int64)
    h[0] = 1
    for t in range(1, n):
        v = (h[:t] + AQ[:t, t]).max()
        h[t] = v if v > 1 else 1
    Lq = Lm1[q]
    tl[n - 1] = Lq[n - 1]
    for t in range(n - 2, -1, -1):
        v = (AQ[t, t + 1:] + tl[t + 1:]).max()
        tl[t] = v if v > Lq[t] else Lq[t]
    return h, tl

def reloc_profile(q, x_pos, A, Lm1):
    """For removing q[x_pos] and inserting at each position p of the remaining sequence (0..n-1),
    return (M_minus, through) with exact makespan max(M_minus, through[p])."""
    x = q[x_pos]
    r = np.delete(q, x_pos)
    h, tl = heads_tails(r, A, Lm1)
    Mm = int((h + tl).max())
    a = h + A[r, x]                     # path into x from u
    H = np.empty(len(r) + 1, dtype=np.int64)
    H[0] = 1
    H[1:] = np.maximum(np.maximum.accumulate(a), 1)
    b = A[x, r] + tl                    # path out of x to v
    T = np.empty(len(r) + 1, dtype=np.int64)
    T[-1] = Lm1[x]
    T[:-1] = np.maximum(np.maximum.accumulate(b[::-1])[::-1], Lm1[x])
    return Mm, H + T, r
