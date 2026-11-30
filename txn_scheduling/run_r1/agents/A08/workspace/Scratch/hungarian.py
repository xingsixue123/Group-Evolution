import numpy as np
def hungarian(C):
    # min-cost assignment, C square numpy array; returns (cost, assign row->col)
    n = C.shape[0]
    INF = float('inf')
    u = np.zeros(n+1); v = np.zeros(n+1); p = np.zeros(n+1, dtype=int); way = np.zeros(n+1, dtype=int)
    for i in range(1, n+1):
        p[0] = i; j0 = 0
        minv = np.full(n+1, INF); used = np.zeros(n+1, dtype=bool)
        while True:
            used[j0] = True; i0 = p[j0]
            cur = C[i0-1, :] - u[i0] - v[1:]
            free = ~used[1:]
            upd = free & (cur < minv[1:])
            minv[1:][upd] = cur[upd]; way[1:][upd] = j0
            mv = np.where(free, minv[1:], INF)
            j1 = int(np.argmin(mv)) + 1; delta = mv[j1-1]
            u[p[used]] += delta; v[used] -= delta
            minv[1:][free] -= delta
            j0 = j1
            if p[j0] == 0: break
        while True:
            j1 = way[j0]; p[j0] = p[j1]; j0 = j1
            if j0 == 0: break
    a = np.zeros(n, dtype=int)
    for j in range(1, n+1): a[p[j]-1] = j-1
    return C[np.arange(n), a].sum(), a
