import numpy as np, random, math, time

def compile_np(workload):
    n = workload.num_txns
    keyid = {}
    per = []
    for ops in workload.txns:
        d = {}
        Ln = ops[0][3] if ops else 1
        for (o, k, p, L) in ops:
            kid = keyid.setdefault(k, len(keyid))
            e = d.setdefault(kid, [10**6, 10**6, -10**6, -10**6])  # rmin, wmin, amax, wmax
            if o == 'w':
                e[1] = min(e[1], p); e[3] = max(e[3], p)
            else:
                e[0] = min(e[0], p)
            e[2] = max(e[2], p)
        per.append((d, Ln))
    K = len(keyid)
    m = max(1, max(len(d) for d, _ in per))
    D = K  # dummy key
    KI = np.full((n, m), D, dtype=np.int64)
    RC = np.full((n, m), -10**6, dtype=np.int64)  # s >= mw + RC  (RC = 2 - rmin)
    WC = np.full((n, m), -10**6, dtype=np.int64)  # s >= ma + WC  (WC = 2 - wmin)
    AU = np.full((n, m), -10**6, dtype=np.int64)  # ma <- s + AU (AU = amax - 1)
    WU = np.full((n, m), -10**6, dtype=np.int64)  # mw <- s + WU
    LN = np.zeros(n, dtype=np.int64)
    for j, (d, Ln) in enumerate(per):
        LN[j] = Ln
        for c, (kid, (rmin, wmin, amax, wmax)) in enumerate(sorted(d.items())):
            KI[j, c] = kid
            if rmin < 10**6: RC[j, c] = 2 - rmin
            if wmin < 10**6: WC[j, c] = 2 - wmin
            AU[j, c] = amax - 1
            if wmax > -10**6: WU[j, c] = wmax - 1
    return dict(n=n, K=K, m=m, KI=KI, RC=RC, WC=WC, AU=AU, WU=WU, LN=LN)

NEG = -10**7

def batch_cost(C, seqs):
    """seqs: (B, n) int array. returns makespans (B,)"""
    B, n = seqs.shape
    K1 = C['K'] + 1
    KI, RC, WC, AU, WU, LN = C['KI'], C['RC'], C['WC'], C['AU'], C['WU'], C['LN']
    mw = np.full(B * K1, NEG, dtype=np.int64)
    ma = np.full(B * K1, NEG, dtype=np.int64)
    off = (np.arange(B, dtype=np.int64) * K1)[:, None]
    M = np.zeros(B, dtype=np.int64)
    for k in range(n):
        j = seqs[:, k]
        idx = KI[j] + off
        a = mw[idx] + RC[j]
        b = ma[idx] + WC[j]
        s = np.maximum(np.maximum(a, b).max(1), 1)
        sc = s[:, None]
        np.maximum(ma[idx], sc + AU[j], out=a); ma[idx] = a
        np.maximum(mw[idx], sc + WU[j], out=b); mw[idx] = b
        np.maximum(M, s + LN[j] - 1, out=M)
    return M
