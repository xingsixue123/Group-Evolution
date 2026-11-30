import numpy as np

NEG = -(1 << 40)


def lag_matrix(E):
    """D[i, j] = smallest start offset of j after i when i precedes j (NEG if no conflict)."""
    n = E.n
    BIG = 1 << 20
    D = np.full((n, n), NEG, dtype=np.int64)
    by_key = {}
    for i, t in enumerate(E.txs):
        for (k, pw, pr, ua, uw) in t:
            by_key.setdefault(k, []).append((i, pw, pr, ua, uw))
    for k, lst in by_key.items():
        if len(lst) < 2:
            continue
        a = np.array(lst, dtype=np.int64)
        idx = a[:, 0]; pw = a[:, 1]; pr = a[:, 2]; ua = a[:, 3]; uw = a[:, 4]
        mn = np.minimum(pw, pr)
        hasw = pw < BIG
        # i writes: uw_i - min_j + 1 ; j writes: ua_i - pw_j + 1
        l1 = np.where(hasw[:, None], uw[:, None] - mn[None, :] + 1, NEG)
        l2 = np.where(hasw[None, :], ua[:, None] - pw[None, :] + 1, NEG)
        lag = np.maximum(l1, l2)
        sub = D[np.ix_(idx, idx)]
        D[np.ix_(idx, idx)] = np.maximum(sub, lag)
    np.fill_diagonal(D, NEG)
    return D


class Lag:
    def __init__(self, E):
        self.E = E
        self.D = lag_matrix(E)
        self.Lm1 = np.array(E.lens, dtype=np.int64) - 1

    def heads_tails(self, order):
        """order: int array. Returns (s, tl, ms): start times, tails (longest path from start to the end), makespan."""
        m = len(order)
        Ds = self.D[np.ix_(order, order)]
        s = np.ones(m, dtype=np.int64)
        for t in range(1, m):
            v = (s[:t] + Ds[:t, t]).max()
            if v > 1:
                s[t] = v
        Lm = self.Lm1[order]
        tl = Lm.copy()
        for t in range(m - 2, -1, -1):
            v = (Ds[t, t + 1:] + tl[t + 1:]).max()
            if v > tl[t]:
                tl[t] = v
        ms = int((s + Lm).max()) if m else 0
        return s, tl, ms

    def probe(self, order, s, tl, ms, X):
        """cost (q, m+1): makespan of inserting X[a] at position p; also through (q, m+1) = path through X[a]."""
        X = np.asarray(X, dtype=np.int64)
        q = len(X)
        m = len(order)
        A = s[None, :] + self.D[np.ix_(order, X)].T          # (q, m): s_u + D[u, x]
        H = np.ones((q, m + 1), dtype=np.int64)
        if m:
            H[:, 1:] = np.maximum(np.maximum.accumulate(A, axis=1), 1)
        Bm = self.D[np.ix_(X, order)] + tl[None, :]            # (q, m): D[x, u] + tl_u
        T = np.empty((q, m + 1), dtype=np.int64)
        T[:, m] = self.Lm1[X]
        if m:
            T[:, :m] = np.maximum(np.maximum.accumulate(Bm[:, ::-1], axis=1)[:, ::-1], self.Lm1[X][:, None])
        through = H + T
        return np.maximum(through, ms), through, H
