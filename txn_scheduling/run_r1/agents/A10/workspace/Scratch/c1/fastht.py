import numpy as np
NEG = -10**9
def compile_ops(workload):
    cnt = {}
    for t in workload.txns:
        for (o, k, p, _) in t: cnt[k] = cnt.get(k, 0) + 1
    keys = {}; T = []
    for t in workload.txns:
        rd = []; wr = []
        for (o, k, p, _) in t:
            if cnt[k] < 2: continue
            ki = keys.setdefault(k, len(keys))
            (wr if o == 'w' else rd).append((ki, p))
        T.append((tuple(rd), tuple(wr), t[0][3] if t else 1))
    return T, max(1, len(keys))

def heads_tails_py(R, T, nk):
    W = [NEG] * nk; A = [NEG] * nk; s = []
    for j in R:
        rd, wr, L = T[j]; st = 1
        for k, p in rd:
            v = W[k] - p + 2
            if v > st: st = v
        for k, p in wr:
            v = A[k] - p + 2
            if v > st: st = v
        for k, p in rd:
            t = st + p - 1
            if t > A[k]: A[k] = t
        for k, p in wr:
            t = st + p - 1
            W[k] = t
            if t > A[k]: A[k] = t
        s.append(st)
    RW = [NEG] * nk; RR = [NEG] * nk; q = [0] * len(R)
    for idx in range(len(R) - 1, -1, -1):
        rd, wr, L = T[R[idx]]; v = L - 1
        for k, p in rd:
            x = p + 1 + RW[k]
            if x > v: v = x
        for k, p in wr:
            x = p + 1 + (RW[k] if RW[k] > RR[k] else RR[k])
            if x > v: v = x
        for k, p in rd:
            x = v - p
            if x > RR[k]: RR[k] = x
        for k, p in wr:
            x = v - p
            if x > RW[k]: RW[k] = x
        q[idx] = v
    return s, q
