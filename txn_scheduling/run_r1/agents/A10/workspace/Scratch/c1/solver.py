import random, math, time

def compile_workload(workload):
    cnt = {}
    for t in workload.txns:
        for (o, k, p, _) in t:
            cnt[k] = cnt.get(k, 0) + 1
    keys = {}
    T = []
    for t in workload.txns:
        rd = []; wr = []
        L = t[0][3] if t else 1
        for (o, k, p, _) in t:
            if cnt[k] < 2:
                continue
            ki = keys.setdefault(k, len(keys))
            (wr if o == 'w' else rd).append((ki, p))
        # stored value per key = op time + 2 ; start bound = stored - p ; update stored = s + p + 1
        T.append((tuple(rd), tuple(wr), L, tuple((k, p + 1) for k, p in rd), tuple((k, p + 1) for k, p in wr)))
    return T, max(1, len(keys))

NEG = -10**9

def evaluate(T, nk, seq, start=0, W=None, A=None, M=0, S=0, snaps=None):
    if W is None:
        W = [NEG] * nk; A = [NEG] * nk
    for idx in range(start, len(seq)):
        if snaps is not None:
            snaps[idx] = (W[:], A[:], M, S)
        rd, wr, L, rdu, wru = T[seq[idx]]
        s = 1
        for k, p in rd:
            v = W[k] - p
            if v > s: s = v
        for k, p in wr:
            v = A[k] - p
            if v > s: s = v
        for k, q in rdu:
            t = s + q
            if t > A[k]: A[k] = t
        for k, q in wru:
            t = s + q
            W[k] = t
            if t > A[k]: A[k] = t
        e = s + L - 1
        S += e
        if e > M: M = e
    return M, S

def evaluate_lim(T, nk, seq, start, W, A, M, S, lim, alpha):
    # returns (M,S) or None if the objective M + alpha*S exceeds lim
    for idx in range(start, len(seq)):
        rd, wr, L, rdu, wru = T[seq[idx]]
        s = 1
        for k, p in rd:
            v = W[k] - p
            if v > s: s = v
        for k, p in wr:
            v = A[k] - p
            if v > s: s = v
        for k, q in rdu:
            t = s + q
            if t > A[k]: A[k] = t
        for k, q in wru:
            t = s + q
            W[k] = t
            if t > A[k]: A[k] = t
        e = s + L - 1
        S += e
        if e > M: M = e
        if M + alpha * S > lim:
            return None
    return M, S

def sa(T, nk, seq, secs, rnd, T0=1.5, T1=0.05, alpha=None, lb=0):
    n = len(seq)
    if alpha is None:
        alpha = 0.5 / (n * n)
    seq = seq[:]
    snaps = [None] * n
    M, S = evaluate(T, nk, seq, snaps=snaps)
    cur = M + alpha * S
    best = M; bestseq = seq[:]
    t0 = time.time(); it = 0
    temp = T0
    while True:
        if (it & 255) == 0:
            el = time.time() - t0
            if el > secs or best <= lb: break
            temp = T0 * (T1 / T0) ** (el / secs)
        it += 1
        r = rnd.random()
        i = rnd.randrange(n)
        if r < 0.6:
            j = rnd.randrange(n - 1)
            if j >= i: j += 1
            new = seq[:]
            x = new.pop(i); new.insert(j, x)
            st = i if i < j else j
        elif r < 0.8:
            j = rnd.randrange(n - 1)
            if j >= i: j += 1
            new = seq[:]
            new[i], new[j] = new[j], new[i]
            st = i if i < j else j
        else:
            l = rnd.randint(2, 6)
            if i + l > n: i = n - l
            blk = seq[i:i + l]
            rest = seq[:i] + seq[i + l:]
            j = rnd.randrange(len(rest) + 1)
            if rnd.random() < 0.3: blk = blk[::-1]
            new = rest[:j] + blk + rest[j:]
            st = i if i < j else j
        lim = cur - temp * math.log(rnd.random() + 1e-300)
        sn = snaps[st]
        res = evaluate_lim(T, nk, new, st, sn[0][:], sn[1][:], sn[2], sn[3], lim, alpha)
        if res is None:
            continue
        seq = new
        M, S = evaluate(T, nk, seq, st, sn[0][:], sn[1][:], sn[2], sn[3], snaps=snaps)
        cur = M + alpha * S
        if M < best:
            best = M; bestseq = seq[:]
    return best, bestseq, it
