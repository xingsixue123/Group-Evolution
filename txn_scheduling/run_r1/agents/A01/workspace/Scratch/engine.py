import numpy as np

BIG = 1 << 20


def compile_workload(workload):
    """Per txn: list of (key, pw, pr, ua, uw) over unique keys; pw/pr = min write/read pos (BIG if none),
    ua = max pos, uw = max write pos (-BIG if none). Returns (txs, lens, nk)."""
    keymap = {}
    txs = []
    lens = []
    for txn in workload.txns:
        L = txn[0][3] if txn else 0
        d = {}
        for (t, k, p, _) in txn:
            ki = keymap.setdefault(k, len(keymap))
            e = d.setdefault(ki, [BIG, BIG, -BIG, -BIG])
            if t == 'w':
                e[0] = min(e[0], p)
                e[3] = max(e[3], p)
            else:
                e[1] = min(e[1], p)
            e[2] = max(e[2], p)
        txs.append([(k, e[0], e[1], e[2], e[3]) for k, e in d.items()])
        lens.append(L)
    return txs, lens, len(keymap)


class Engine:
    def __init__(self, workload):
        self.txs, self.lens, self.nk = compile_workload(workload)
        self.n = len(self.txs)
        # python-friendly flattened forms: per txn tuple of (k, 2-pw, 2-pr, ua-1, uw-1)
        self.ptx = [tuple((k, 2 - pw, 2 - pr, ua - 1, uw - 1) for (k, pw, pr, ua, uw) in t) for t in self.txs]
        mo = max(1, max(len(t) for t in self.txs))
        n, nk = self.n, self.nk
        K = np.full((n, mo), nk, dtype=np.int64)
        CW = np.full((n, mo), -BIG, dtype=np.int64)   # 2 - pw
        CR = np.full((n, mo), -BIG, dtype=np.int64)   # 2 - pr
        UA = np.full((n, mo), -BIG, dtype=np.int64)   # ua - 1
        UW = np.full((n, mo), -BIG, dtype=np.int64)   # uw - 1
        for i, t in enumerate(self.ptx):
            for o, (k, cw, cr, ua, uw) in enumerate(t):
                K[i, o] = k; CW[i, o] = cw; CR[i, o] = cr; UA[i, o] = ua; UW[i, o] = uw
        self.K, self.CW, self.CR, self.UA, self.UW = K, CW, CR, UA, UW
        self.Lm1 = np.array(self.lens, dtype=np.int64) - 1

    # ---------------- pure python, exact, with optional abort ----------------
    def cost(self, seq, limit=None):
        """Makespan of seq; if limit given, returns a value > limit as soon as the makespan exceeds it."""
        W = [0] * self.nk
        A = [0] * self.nk
        ms = 0
        ptx = self.ptx
        lens = self.lens
        for i in seq:
            s = 1
            t = ptx[i]
            for (k, cw, cr, ua, uw) in t:
                v = A[k] + cw
                if v > s:
                    s = v
                v = W[k] + cr
                if v > s:
                    s = v
            for (k, cw, cr, ua, uw) in t:
                v = s + ua
                if v > A[k]:
                    A[k] = v
                v = s + uw
                if v > W[k]:
                    W[k] = v
            e = s + lens[i] - 1
            if e > ms:
                ms = e
                if limit is not None and ms > limit:
                    return ms
        return ms

    def state_after(self, seq):
        W = [0] * self.nk
        A = [0] * self.nk
        ms = 0
        for i in seq:
            ms = self._step(i, W, A, ms)
        return W, A, ms

    def _step(self, i, W, A, ms):
        s = 1
        t = self.ptx[i]
        for (k, cw, cr, ua, uw) in t:
            v = A[k] + cw
            if v > s:
                s = v
            v = W[k] + cr
            if v > s:
                s = v
        for (k, cw, cr, ua, uw) in t:
            v = s + ua
            if v > A[k]:
                A[k] = v
            v = s + uw
            if v > W[k]:
                W[k] = v
        e = s + self.lens[i] - 1
        return e if e > ms else ms

    # ---------------- numpy batch ----------------
    def batch_cost(self, seqs, W0=None, A0=None, ms0=0):
        """seqs: int array (B, m). Optional common start state. Returns makespans (B,)."""
        B, m = seqs.shape
        nk1 = self.nk + 1
        if W0 is None:
            W = np.zeros((B, nk1), dtype=np.int64)
            A = np.zeros((B, nk1), dtype=np.int64)
        else:
            W = np.tile(np.append(np.asarray(W0, dtype=np.int64), 0), (B, 1))
            A = np.tile(np.append(np.asarray(A0, dtype=np.int64), 0), (B, 1))
        ms = np.full(B, ms0, dtype=np.int64)
        rows = np.arange(B)[:, None]
        K, CW, CR, UA, UW, Lm1 = self.K, self.CW, self.CR, self.UA, self.UW, self.Lm1
        for t in range(m):
            tx = seqs[:, t]
            Kt = K[tx]
            need = np.maximum(A[rows, Kt] + CW[tx], W[rows, Kt] + CR[tx]).max(1)
            s = np.maximum(need, 1)
            sc = s[:, None]
            A[rows, Kt] = np.maximum(A[rows, Kt], sc + UA[tx])
            W[rows, Kt] = np.maximum(W[rows, Kt], sc + UW[tx])
            np.maximum(ms, s + Lm1[tx], out=ms)
        return ms


def probe_insert(E, P, x):
    """Makespans of P[:r] + [x] + P[r:] for r = 0..len(P) (numpy array of length len(P)+1)."""
    m = len(P)
    B = m + 1
    nk1 = E.nk + 1
    W = np.zeros((B, nk1), dtype=np.int64)
    A = np.zeros((B, nk1), dtype=np.int64)
    ms = np.zeros(B, dtype=np.int64)
    se = np.zeros(B, dtype=np.int64)
    K, CW, CR, UA, UW, Lm1 = E.K, E.CW, E.CR, E.UA, E.UW, E.Lm1
    Parr = np.asarray(P, dtype=np.int64)
    # step t (0..m): rows 0..t-1 process P[t-1]; row t processes x on top of base state (= prefix P[:t]);
    # base state is kept in row t before the step (rows >= t are all equal to the base).
    # explicit base state
    Wb = np.zeros(nk1, dtype=np.int64)
    Ab = np.zeros(nk1, dtype=np.int64)
    msb = 0
    seb = 0
    Kx, CWx, CRx, UAx, UWx, Lx = K[x], CW[x], CR[x], UA[x], UW[x], Lm1[x]
    for t in range(m + 1):
        # row t starts from base and processes x
        W[t] = Wb
        A[t] = Ab
        ms[t] = msb
        se[t] = seb
        if t > 0:
            # rows 0..t-1 process P[t-1]
            tx = Parr[t - 1]
            Kt = K[tx]
            Wa = W[:t]
            Aa = A[:t]
            need = np.maximum(Aa[:, Kt] + CW[tx], Wa[:, Kt] + CR[tx]).max(1)
            s = np.maximum(need, 1)[:, None]
            Aa[:, Kt] = np.maximum(Aa[:, Kt], s + UA[tx])
            Wa[:, Kt] = np.maximum(Wa[:, Kt], s + UW[tx])
            e = s[:, 0] + Lm1[tx]
            np.maximum(ms[:t], e, out=ms[:t])
            se[:t] += e
        # row t processes x
        s = max(1, int(np.maximum(A[t, Kx] + CWx, W[t, Kx] + CRx).max()))
        A[t, Kx] = np.maximum(A[t, Kx], s + UAx)
        W[t, Kx] = np.maximum(W[t, Kx], s + UWx)
        ms[t] = max(ms[t], s + Lx)
        se[t] += s + Lx
        # advance base by P[t]
        if t < m:
            tx = Parr[t]
            Kt = K[tx]
            s = max(1, int(np.maximum(Ab[Kt] + CW[tx], Wb[Kt] + CR[tx]).max()))
            Ab[Kt] = np.maximum(Ab[Kt], s + UA[tx])
            Wb[Kt] = np.maximum(Wb[Kt], s + UW[tx])
            msb = max(msb, s + int(Lm1[tx]))
            seb += s + int(Lm1[tx])
    return ms, se


def cost2(E, seq):
    """(makespan, sum of end times)."""
    W = [0] * E.nk
    A = [0] * E.nk
    ms = 0
    se = 0
    ptx = E.ptx
    lens = E.lens
    for i in seq:
        s = 1
        t = ptx[i]
        for (k, cw, cr, ua, uw) in t:
            v = A[k] + cw
            if v > s:
                s = v
            v = W[k] + cr
            if v > s:
                s = v
        for (k, cw, cr, ua, uw) in t:
            v = s + ua
            if v > A[k]:
                A[k] = v
            v = s + uw
            if v > W[k]:
                W[k] = v
        e = s + lens[i] - 1
        se += e
        if e > ms:
            ms = e
    return ms, se


def probe_multi(E, P, X):
    """ms, se arrays of shape (len(X), len(P)+1): insert X[a] at position r of P."""
    m = len(P)
    q = len(X)
    nk1 = E.nk + 1
    # row layout: row index = r * q + a  (so rows with r < t are a prefix block)
    B = (m + 1) * q
    W = np.zeros((B, nk1), dtype=np.int64)
    A = np.zeros((B, nk1), dtype=np.int64)
    ms = np.zeros(B, dtype=np.int64)
    se = np.zeros(B, dtype=np.int64)
    K, CW, CR, UA, UW, Lm1 = E.K, E.CW, E.CR, E.UA, E.UW, E.Lm1
    Xa = np.asarray(X, dtype=np.int64)
    KX, CWX, CRX, UAX, UWX, LX = K[Xa], CW[Xa], CR[Xa], UA[Xa], UW[Xa], Lm1[Xa]
    qr = np.arange(q)[:, None]
    Wb = np.zeros(nk1, dtype=np.int64)
    Ab = np.zeros(nk1, dtype=np.int64)
    msb = 0
    seb = 0
    for t in range(m + 1):
        lo = t * q
        hi = lo + q
        W[lo:hi] = Wb
        A[lo:hi] = Ab
        ms[lo:hi] = msb
        se[lo:hi] = seb
        if t > 0:
            tx = P[t - 1]
            Kt = K[tx]
            Wa = W[:lo]
            Aa = A[:lo]
            need = np.maximum(Aa[:, Kt] + CW[tx], Wa[:, Kt] + CR[tx]).max(1)
            s = np.maximum(need, 1)[:, None]
            Aa[:, Kt] = np.maximum(Aa[:, Kt], s + UA[tx])
            Wa[:, Kt] = np.maximum(Wa[:, Kt], s + UW[tx])
            e = s[:, 0] + Lm1[tx]
            np.maximum(ms[:lo], e, out=ms[:lo])
            se[:lo] += e
        # rows lo..hi process their own x
        Ab_ = A[lo:hi]
        Wb_ = W[lo:hi]
        ga = Ab_[qr, KX]
        gw = Wb_[qr, KX]
        s = np.maximum(np.maximum(ga + CWX, gw + CRX).max(1), 1)[:, None]
        Ab_[qr, KX] = np.maximum(ga, s + UAX)
        Wb_[qr, KX] = np.maximum(gw, s + UWX)
        e = s[:, 0] + LX
        np.maximum(ms[lo:hi], e, out=ms[lo:hi])
        se[lo:hi] += e
        if t < m:
            tx = P[t]
            Kt = K[tx]
            s = max(1, int(np.maximum(Ab[Kt] + CW[tx], Wb[Kt] + CR[tx]).max()))
            Ab[Kt] = np.maximum(Ab[Kt], s + UA[tx])
            Wb[Kt] = np.maximum(Wb[Kt], s + UW[tx])
            e = s + int(Lm1[tx])
            if e > msb:
                msb = e
            seb += e
    return ms.reshape(m + 1, q).T, se.reshape(m + 1, q).T
