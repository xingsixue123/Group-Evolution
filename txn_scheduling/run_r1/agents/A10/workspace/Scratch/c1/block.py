import numpy as np
NEGI = -10**6
def block_scan(B, s, q, Ra, D, L):
    """through-block cost for every insertion position p = 0..len(Ra) of the block B (fixed internal order)."""
    m = len(B); n = len(Ra)
    Hs = []; Ts = []
    for b in B:
        H = np.empty(n + 1, dtype=np.int64); H[0] = 1
        if n: H[1:] = np.maximum.accumulate(np.maximum(s + D[Ra, b], 1))
        T = np.empty(n + 1, dtype=np.int64); T[n] = L[b] - 1
        if n: T[:n] = np.maximum(np.maximum.accumulate((D[b, Ra] + q)[::-1])[::-1], L[b] - 1)
        Hs.append(H); Ts.append(T)
    best = None
    for u in range(m):
        Pu = [None] * m; Pu[u] = 0
        for v in range(u + 1, m):
            val = None
            for w in range(u, v):
                if Pu[w] is not None and D[B[w], B[v]] > NEGI:
                    x = Pu[w] + int(D[B[w], B[v]])
                    if val is None or x > val: val = x
            Pu[v] = val
        for v in range(u, m):
            if Pu[v] is None: continue
            c = Hs[u] + Pu[v] + Ts[v]
            best = c if best is None else np.maximum(best, c)
    return best
