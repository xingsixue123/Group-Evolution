import numpy as np, random, math, time
NEG = -10**6
def wmatrix(workload):
    n = workload.num_txns
    L = np.array([t[0][3] if t else 1 for t in workload.txns], dtype=np.int64)
    acc = {}
    for j, ops in enumerate(workload.txns):
        for (o, k, p, _) in ops:
            acc.setdefault(k, []).append((j, p, o == 'w'))
    W = np.full((n, n), NEG, dtype=np.int64)
    for k, lst in acc.items():
        for (i, pi, wi) in lst:
            for (j, pj, wj) in lst:
                if i != j and (wi or wj):
                    v = pi - pj + 1
                    if v > W[i, j]: W[i, j] = v
    return W, L
def heads_tails(W, L, R):
    m = len(R)
    S = np.empty(m, dtype=np.int64); T = np.empty(m, dtype=np.int64)
    if m == 0: return S, T, 0
    WR = W[np.ix_(R, R)]
    S[0] = 1
    for k in range(1, m):
        v = (S[:k] + WR[:k, k]).max()
        S[k] = v if v > 1 else 1
    LR = L[R] - 1
    T[m-1] = LR[m-1]
    for k in range(m-2, -1, -1):
        v = (WR[k, k+1:] + T[k+1:]).max()
        T[k] = v if v > LR[k] else LR[k]
    return S, T, int((S + T).max())
def insert_costs(W, L, R, S, T, M0, X):
    """costs (len(X), m+1) of inserting each x in X at each position b of R."""
    R = np.asarray(R); X = np.asarray(X)
    q = len(X); m = len(R)
    out = np.empty((q, m + 1), dtype=np.int64)
    if m == 0:
        out[:, 0] = L[X]; return out
    pre = S[None, :] + W[np.ix_(R, X)].T           # (q,m)
    st = np.empty((q, m + 1), dtype=np.int64); st[:, 0] = 1
    st[:, 1:] = np.maximum(np.maximum.accumulate(pre, axis=1), 1)
    suf = W[np.ix_(X, R)] + T[None, :]             # (q,m)
    tl = np.empty((q, m + 1), dtype=np.int64)
    tl[:, m] = NEG
    tl[:, :m] = np.maximum.accumulate(suf[:, ::-1], axis=1)[:, ::-1]
    tl = np.maximum(tl, (L[X] - 1)[:, None])
    return np.maximum(st + tl, M0)
def cost(W, L, R):
    return heads_tails(W, L, list(R))[2]
