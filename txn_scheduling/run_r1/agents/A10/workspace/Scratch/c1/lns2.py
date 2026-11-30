import numpy as np, random, time, math
NEGI = -10**6

def dmatrix(workload):
    n = workload.num_txns
    ops = [[(o, k, p) for (o, k, p, _) in t] for t in workload.txns]
    L = np.array([t[0][3] if t else 1 for t in workload.txns], dtype=np.int64)
    D = np.full((n, n), NEGI, dtype=np.int64)
    bykey = {}
    for i in range(n):
        for (o, k, p) in ops[i]:
            bykey.setdefault(k, []).append((i, o, p))
    for k, lst in bykey.items():
        for (i, oi, pi) in lst:
            for (j, oj, pj) in lst:
                if i != j and (oi == 'w' or oj == 'w'):
                    v = pi - pj + 1
                    if v > D[i, j]: D[i, j] = v
    return D, L

def heads_tails_np(R, D, L):
    m = len(R)
    Ra = np.array(R, dtype=np.int64)
    Dsub = D[np.ix_(Ra, Ra)]
    s = np.ones(m, dtype=np.int64)
    for j in range(1, m):
        v = (s[:j] + Dsub[:j, j]).max()
        if v > 1: s[j] = v
    Lr = L[Ra] - 1
    q = Lr.copy()
    for i in range(m - 2, -1, -1):
        v = (Dsub[i, i + 1:] + q[i + 1:]).max()
        if v > q[i]: q[i] = v
    return s, q, Ra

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


_CT = {}

def heads_tails(R, D, L):
    T, nk = _CT['T'], _CT['nk']
    s, q = heads_tails_py(R, T, nk)
    return np.array(s, dtype=np.int64), np.array(q, dtype=np.int64), np.array(R, dtype=np.int64)

def scan(t, s, q, Ra, D, L):
    """cost through t for every insertion position p=0..m (t before Ra[p])"""
    m = len(Ra)
    a = s + D[Ra, t]                      # head candidates
    H = np.empty(m + 1, dtype=np.int64); H[0] = 1
    if m: H[1:] = np.maximum.accumulate(np.maximum(a, 1))
    b = D[t, Ra] + q
    Tt = np.empty(m + 1, dtype=np.int64); Tt[m] = L[t] - 1
    if m: Tt[:m] = np.maximum(np.maximum.accumulate(b[::-1])[::-1], L[t] - 1)
    return H + Tt

def cost_of(R, D, L):
    s, q, Ra = heads_tails(R, D, L)
    return int((s + q).max()) if len(R) else 0

def evalfull(R, D, L):
    s, q, Ra = heads_tails(R, D, L)
    sq = s + q
    M = int(sq.max())
    return M, int((sq == M).sum()), int(sq.sum())

def reinsert(R, rem, D, L, rnd, mode):
    R = R[:]
    rem = rem[:]
    while rem:
        s, q, Ra = heads_tails(R, D, L)
        MR = int((s + q).max()) if len(R) else 0
        best = None
        for t in rem:
            c = np.maximum(scan(t, s, q, Ra, D, L), MR)
            c2 = c * 1000 + rnd_noise(len(c), rnd)
            o = np.argsort(c2, kind='stable')
            b0 = c[o[0]]
            reg = (c[o[1]] - b0) if len(o) > 1 else 0
            key = (-reg, b0) if mode == 'regret' else (b0,)
            if best is None or key < best[0]:
                best = (key, t, int(o[0]))
        _, t, p = best
        R.insert(p, t)
        rem.remove(t)
    return R

def rnd_noise(m, rnd):
    return np.array([rnd.random() * 999 for _ in range(m)])

def lns(seq, D, L, secs, rnd, kmin=3, kmax=12, lb=0):
    n = len(seq)
    cur = seq[:]; curv = evalfull(cur, D, L)
    best = cur[:]; bestv = curv
    t0 = time.time(); it = 0
    conf = [np.nonzero(D[i] > NEGI)[0] for i in range(n)]
    while time.time() - t0 < secs and bestv[0] > lb:
        it += 1
        k = rnd.randint(kmin, kmax)
        r = rnd.random()
        if r < 0.4:
            rem = rnd.sample(cur, k)
        elif r < 0.7:
            seed = rnd.randrange(n); pool = list(conf[seed])
            rem = [seed] + rnd.sample(pool, min(k - 1, len(pool)))
            rem = list(dict.fromkeys(rem))
        else:
            i = rnd.randrange(n - k + 1); rem = cur[i:i + k]
        R = [x for x in cur if x not in set(rem)]
        rnd.shuffle(rem)
        new = reinsert(R, rem, D, L, rnd, 'regret' if rnd.random() < 0.5 else 'greedy')
        v = evalfull(new, D, L)
        if v[:2] <= curv[:2]:
            cur, curv = new, v
            if v < bestv:
                best, bestv = new[:], v
    return bestv[0], best, it
