import random, math, time
def compile_py(workload):
    keyid = {}; T = []
    for ops in workload.txns:
        d = {}
        Ln = ops[0][3] if ops else 1
        for (o, k, p, L) in ops:
            kid = keyid.setdefault(k, len(keyid))
            e = d.setdefault(kid, [10**6, 10**6, -10**6, -10**6])
            if o == 'w': e[1] = min(e[1], p); e[3] = max(e[3], p)
            else: e[0] = min(e[0], p)
            e[2] = max(e[2], p)
        rc = tuple((k, 2 - e[0]) for k, e in d.items() if e[0] < 10**6)
        wc = tuple((k, 2 - e[1]) for k, e in d.items() if e[1] < 10**6)
        au = tuple((k, e[2] - 1) for k, e in d.items())
        wu = tuple((k, e[3] - 1) for k, e in d.items() if e[3] > -10**6)
        T.append((rc, wc, au, wu, Ln))
    return T, len(keyid)
NEG = -10**7
def run_from(T, seq, lo, mw, ma, M, snaps=None):
    for k in range(lo, len(seq)):
        if snaps is not None: snaps[k] = (mw[:], ma[:], M)
        rc, wc, au, wu, Ln = T[seq[k]]
        s = 1
        for key, c in rc:
            v = mw[key] + c
            if v > s: s = v
        for key, c in wc:
            v = ma[key] + c
            if v > s: s = v
        for key, c in au:
            v = s + c
            if v > ma[key]: ma[key] = v
        for key, c in wu:
            v = s + c
            if v > mw[key]: mw[key] = v
        e = s + Ln - 1
        if e > M: M = e
    return M
def full_cost(T, K, seq):
    return run_from(T, seq, 0, [NEG]*K, [NEG]*K, 0)
def seq_anneal(T, K, seq0, secs, T0, T1, rnd, maxevals=None, clock=time.time):
    n = len(seq0); seq = list(seq0)
    snaps = [None]*n
    cc = run_from(T, seq, 0, [NEG]*K, [NEG]*K, 0, snaps)
    best = cc; bseq = seq[:]
    t0 = clock(); it = 0; Tm = T0
    while True:
        if (it & 255) == 0:
            el = clock() - t0
            frac = (it / maxevals) if maxevals else (el / secs)
            if frac >= 1: break
            Tm = T0 * (T1 / T0) ** frac
        it += 1
        a = rnd.randrange(n); b = rnd.randrange(n)
        if a == b: continue
        r = rnd.random()
        new = seq[:]
        if r < 0.75:
            x = new.pop(a); new.insert(b, x)
        else:
            new[a], new[b] = new[b], new[a]
        lo = a if a < b else b
        mw, ma, M = snaps[lo]
        thr = cc - Tm * math.log(rnd.random() + 1e-300)
        c = run_from(T, new, lo, mw[:], ma[:], M)
        if c <= thr:
            seq = new; cc = c
            mw, ma, M = snaps[lo]
            run_from(T, seq, lo, mw[:], ma[:], M, snaps)
            if c < best: best = c; bseq = seq[:]
    return best, bseq, it
