NEG = -10**9
def compile2(T, nk):
    """T entries (rd, wr, L) -> fast forms. F = W (0..nk-1) + A (nk..2nk-1); B = RW (0..nk-1) + RR (nk..2nk-1)."""
    out = []
    for rd, wr, L in T:
        cons = tuple([(k, p - 2) for k, p in rd] + [(nk + k, p - 2) for k, p in wr])   # start >= F[i] - off
        rdu = tuple((nk + k, p - 1) for k, p in rd)                                    # A[k] = max(A[k], s + p - 1)
        wru = tuple((k, nk + k, p - 1) for k, p in wr)                                 # W[k] = A[k] = s + p - 1
        bcons = tuple([(k, p + 1) for k, p in rd] + [(k, p + 1) for k, p in wr] + [(nk + k, p + 1) for k, p in wr])
        brd = tuple((nk + k, p) for k, p in rd)                                        # RR[k] = max(RR[k], v - p)
        bwr = tuple((k, nk + k, p) for k, p in wr)                                     # RW[k] = v - p ; RR[k] = NEG
        out.append((cons, rdu, wru, L - 1, bcons, brd, bwr))
    return out

def ht2(R, C, nk):
    F = [NEG] * (2 * nk); s = []
    app = s.append
    for j in R:
        cons, rdu, wru, Lm, _, _, _ = C[j]
        st = 1
        for i, o in cons:
            v = F[i] - o
            if v > st: st = v
        for a, b, o in wru:
            F[a] = F[b] = st + o
        for i, o in rdu:
            t = st + o
            if t > F[i]: F[i] = t
        app(st)
    B = [NEG] * (2 * nk); q = [0] * len(R)
    for idx in range(len(R) - 1, -1, -1):
        _, _, _, Lm, bcons, brd, bwr = C[R[idx]]
        v = Lm
        for i, o in bcons:
            x = B[i] + o
            if x > v: v = x
        for a, b, o in bwr:
            B[a] = v - o; B[b] = NEG
        for i, o in brd:
            x = v - o
            if x > B[i]: B[i] = x
        q[idx] = v
    return s, q
