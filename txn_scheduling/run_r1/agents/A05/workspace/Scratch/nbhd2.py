import numpy as np
NEG = -10**6

def relocate_matrix2(seq, W, L):
    """Same as nbhd.relocate_matrix; layout: rows = position k, columns = removed position r."""
    seq = np.asarray(seq); n = len(seq)
    Wp = W[np.ix_(seq, seq)]; Lp = L[seq]
    S = np.empty((n, n), dtype=np.int64)   # S[k, r]: start of position k when r removed
    S[0] = 1; S[0, 0] = NEG
    for k in range(1, n):
        v = (S[:k] + Wp[:k, k, None]).max(axis=0)
        np.maximum(v, 1, out=v); v[k] = NEG; S[k] = v
    Q = np.empty((n, n), dtype=np.int64)
    Q[n-1] = Lp[n-1] - 1; Q[n-1, n-1] = NEG
    for k in range(n-2, -1, -1):
        v = (Q[k+1:] + Wp[k, k+1:, None]).max(axis=0)
        np.maximum(v, Lp[k] - 1, out=v); v[k] = NEG; Q[k] = v
    MR = (S + (Lp - 1)[:, None]).max(axis=0)
    A = S + Wp                      # A[m, r] = S[m, r] + W[pi_m, pi_r]
    H = np.empty((n+1, n), dtype=np.int64); H[0] = 1
    H[1:] = np.maximum(np.maximum.accumulate(A, axis=0), 1)
    B = Q + Wp.T                    # B[m, r] = W[pi_r, pi_m] + Q[m, r]
    T = np.empty((n+1, n), dtype=np.int64); T[n] = Lp - 1
    T[:n] = np.maximum(np.maximum.accumulate(B[::-1], axis=0)[::-1], (Lp - 1)[None, :])
    C = np.maximum(MR[None, :], H + T)  # C[g, r]
    return C.T, MR
