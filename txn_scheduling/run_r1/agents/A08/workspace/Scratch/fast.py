import numpy as np
NEG = -10**6
def lagmat(L, lag):
    n = len(L)
    A = np.full((n,n), NEG, dtype=np.int64)
    for i in range(n):
        for j in range(n):
            if lag[i][j] is not None: A[i,j] = lag[i][j]
    return A, np.array(L, dtype=np.int64)
def starts(seq, A):
    n = len(seq); s = np.empty(n, dtype=np.int64)
    seq = np.asarray(seq)
    for t in range(n):
        j = seq[t]
        if t: s[t] = max(1, int((s[:t] + A[seq[:t], j]).max()))
        else: s[t] = 1
    return s
def cost(seq, A, Lv):
    s = starts(seq, A); return int((s + Lv[np.asarray(seq)] - 1).max())
