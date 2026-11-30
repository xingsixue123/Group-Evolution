import sys, random, time, math
sys.path.insert(0, '/workspace/Scratch'); sys.path.insert(0, '/app')
import numpy as np
from ht import HT, delay_matrix, NEG

def heads_b(D, S):
    """S: (R, m) int array of sequences. returns heads (R, m)."""
    R, m = S.shape
    Dp = D[S[:, :, None], S[:, None, :]]        # (R, m, m): Dp[r,u,v] = D[S[r,u], S[r,v]]
    s = np.ones((R, m), np.int64)
    for i in range(1, m):
        v = (s[:, :i] + Dp[:, :i, i]).max(1)
        s[:, i] = np.maximum(v, 1)
    return s, Dp

def tails_b(Dp, Ls):
    R, m = Ls.shape
    q = Ls - 1
    for i in range(m - 2, -1, -1):
        v = (Dp[:, i, i + 1:] + q[:, i + 1:]).max(1)
        q[:, i] = np.maximum(v, q[:, i])
    return q

def insert_b(D, L, S, X):
    """insert X[r] into S[r] at every position; returns (vals (R,m+1), thr (R,m+1))."""
    R, m = S.shape
    s, Dp = heads_b(D, S); q = tails_b(Dp, L[S])
    m0 = (s + q).max(1)
    a = s + D[S, X[:, None]]
    b = D[X[:, None], S] + q
    h = np.empty((R, m + 1), np.int64); h[:, 0] = 1
    h[:, 1:] = np.maximum(np.maximum.accumulate(a, axis=1), 1)
    tl = np.empty((R, m + 1), np.int64); lx = (L[X] - 1)[:, None]
    tl[:, m] = lx[:, 0]
    tl[:, :m] = np.maximum(np.maximum.accumulate(b[:, ::-1], axis=1)[:, ::-1], lx)
    thr = h + tl
    return np.maximum(m0[:, None], thr), thr

if __name__ == '__main__':
    from txn_simulator import Workload
    from workloads import *
    w = Workload(WORKLOAD_1); D, L = delay_matrix(w); h = HT(D, L)
    for R in (1, 8, 16, 32, 64):
        S = np.array([random.sample(range(100), 99) for _ in range(R)])
        X = np.array([list(set(range(100)) - set(row))[0] for row in S])
        t = time.time()
        for _ in range(10): vals, thr = insert_b(D, L, S, X)
        dt = (time.time() - t) / 10
        # check
        ok = all((vals[r] == h.insert_costs(list(S[r]), X[r])).all() for r in range(min(R, 4)))
        print('R', R, 'ms per batched insertion', round(dt * 1000, 2), 'per walker', round(dt * 1000 / R, 3), 'exact', ok, flush=True)
