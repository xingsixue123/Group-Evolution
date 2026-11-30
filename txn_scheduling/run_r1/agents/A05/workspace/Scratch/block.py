import numpy as np
NEG = -10**6

def block_matrix(seq, W, L, b):
    """C[r, g]: exact makespan after moving the block at positions r..r+b-1 to just before
    position g (g in 0..n, original coordinates; g in [r, r+b] is the identity). Rows r > n-b invalid."""
    seq = np.asarray(seq); n = len(seq)
    Wp = W[np.ix_(seq, seq)]; Lp = L[seq]
    S = np.empty((n, n), dtype=np.int64)
    S[0] = 1; S[0, 0] = NEG
    for k in range(1, n):
        v = (S[:k] + Wp[:k, k, None]).max(axis=0)
        np.maximum(v, 1, out=v); v[max(0, k - b + 1):k + 1] = NEG; S[k] = v
    Q = np.empty((n, n), dtype=np.int64)
    Q[n-1] = Lp[n-1] - 1; Q[n-1, max(0, n - b):] = NEG
    for k in range(n-2, -1, -1):
        v = (Q[k+1:] + Wp[k, k+1:, None]).max(axis=0)
        np.maximum(v, Lp[k] - 1, out=v); v[max(0, k - b + 1):k + 1] = NEG; Q[k] = v
    MR = (S + (Lp - 1)[:, None]).max(axis=0)
    nr = n - b + 1; rr = np.arange(nr)
    Se = []
    for j in range(b):
        Wj = Wp[:, j:j + nr]                       # Wj[m, r] = W[pi_m, e_j(r)]
        A = S[:, :nr] + Wj
        P = np.empty((n + 1, nr), dtype=np.int64); P[0] = 1
        P[1:] = np.maximum(np.maximum.accumulate(A, axis=0), 1)
        for i in range(j):
            P = np.maximum(P, Se[i] + Wp[rr + i, rr + j][None, :])
        Se.append(P)
    Touts = {}
    for j in range(b - 1, -1, -1):
        Bj = Q[:, :nr] + Wp.T[:, j:j + nr]          # W[e_j, pi_m] + Q[m, r]
        T = np.empty((n + 1, nr), dtype=np.int64); T[n] = Lp[rr + j] - 1
        T[:n] = np.maximum(np.maximum.accumulate(Bj[::-1], axis=0)[::-1], (Lp[rr + j] - 1)[None, :])
        for i in range(j + 1, b):
            T = np.maximum(T, Touts[i] + Wp[rr + j, rr + i][None, :])
        Touts[j] = T
        val = Se[j] + T
        through = val if j == b - 1 else np.maximum(through, val)
    C = np.maximum(MR[None, :nr], through)        # (n+1, nr)
    return C.T

def apply_block(seq, r, b, g):
    seq = list(seq); blk = seq[r:r+b]
    if g > r: return seq[:r] + seq[r+b:g] + blk + seq[g:]
    return seq[:g] + blk + seq[g:r] + seq[r+b:]
