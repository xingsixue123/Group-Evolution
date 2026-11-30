import numpy as np

class Fast:
    def __init__(self, w):
        keys = {}
        self.n = w.num_txns
        self.ops = []      # per txn: list of (kid, pos, isw)
        for t in w.txns:
            lst = []
            for (o, k, p, L) in t:
                if k not in keys: keys[k] = len(keys)
                lst.append((keys[k], p, o == 'w'))
            self.ops.append(lst)
        self.nk = len(keys)
        self.L = [t[0][3] if t else 0 for t in w.txns]
        # python-friendly: per txn tuple of (kid, 2-pos, isw)
        self.pops = [tuple((k, 2 - p, iw, p - 1) for (k, p, iw) in lst) for lst in self.ops]
        m = max(len(x) for x in self.ops)
        n = self.n
        self.K = np.zeros((n, m), np.int64); self.P = np.zeros((n, m), np.int64)
        self.Wr = np.zeros((n, m), bool); self.V = np.zeros((n, m), bool)
        for i, lst in enumerate(self.ops):
            for j, (k, p, iw) in enumerate(lst):
                self.K[i, j] = k; self.P[i, j] = p; self.Wr[i, j] = iw; self.V[i, j] = True
        self.Ln = np.array(self.L, np.int64)

    def cost(self, seq):
        LA = [-10**6] * self.nk; LW = [-10**6] * self.nk
        pops = self.pops; L = self.L; mk = 0
        for j in seq:
            ops = pops[j]; s = 1
            for (k, c, iw, d) in ops:
                v = (LA[k] if iw else LW[k]) + c
                if v > s: s = v
            for (k, c, iw, d) in ops:
                t = s + d
                if t > LA[k]: LA[k] = t
                if iw and t > LW[k]: LW[k] = t
            e = s + L[j] - 1
            if e > mk: mk = e
        return mk

class Batch:
    """Batched per-key state evaluation (numpy)."""
    NEG = -10**6
    def __init__(self, f):
        self.f = f; n = f.n
        self.req = []   # per txn: (keys, c, iw) for requirement
        self.upd = []   # per txn: (uk, dA, wk, dW)
        for lst in f.ops:
            ks = np.array([k for k, p, iw in lst], np.int64)
            c = np.array([2 - p for k, p, iw in lst], np.int64)
            iw = np.array([iw for k, p, iw in lst], bool)
            dA = {}; dW = {}
            for k, p, w_ in lst:
                dA[k] = max(dA.get(k, -1), p - 1)
                if w_: dW[k] = max(dW.get(k, -1), p - 1)
            uk = np.array(sorted(dA), np.int64); da = np.array([dA[k] for k in sorted(dA)], np.int64)
            wk = np.array(sorted(dW), np.int64); dw = np.array([dW[k] for k in sorted(dW)], np.int64)
            self.req.append((ks, c, iw)); self.upd.append((uk, da, wk, dw))
        self.L = f.Ln

    def apply(self, LA, LW, j):
        """apply txn j to all rows of LA/LW in place; return start times (R,)."""
        ks, c, iw = self.req[j]
        if len(ks) == 0:
            return np.ones(LA.shape[0], np.int64)
        req = np.where(iw, LA[:, ks], LW[:, ks]) + c
        s = req.max(1); np.maximum(s, 1, out=s)
        uk, da, wk, dw = self.upd[j]
        LA[:, uk] = np.maximum(LA[:, uk], s[:, None] + da)
        if len(wk):
            LW[:, wk] = np.maximum(LW[:, wk], s[:, None] + dw)
        return s

    def snapshots(self, seq):
        m = len(seq); nk = self.f.nk
        SA = np.full((m + 1, nk), self.NEG, np.int64); SW = SA.copy(); MK = np.zeros(m + 1, np.int64)
        LA = SA[0:1].copy(); LW = SW[0:1].copy(); mk = 0
        for t, j in enumerate(seq):
            s = self.apply(LA, LW, j)
            mk = max(mk, int(s[0]) + int(self.L[j]) - 1)
            SA[t + 1] = LA[0]; SW[t + 1] = LW[0]; MK[t + 1] = mk
        return SA, SW, MK

    def insert_scan(self, seq, x, snaps=None):
        """makespan of inserting x at every position b=0..m of seq (x not in seq). Returns (m+1,) array."""
        SA, SW, MK = snaps if snaps is not None else self.snapshots(seq)
        LA = SA.copy(); LW = SW.copy()
        s = self.apply(LA, LW, x)
        mk = np.maximum(MK, s + self.L[x] - 1)
        L = self.L
        for t, j in enumerate(seq):
            R = t + 1
            la = LA[:R]; lw = LW[:R]
            s = self.apply(la, lw, j)
            np.maximum(mk[:R], s + L[j] - 1, out=mk[:R])
        return mk

def cost_parts(self, seq):
    LA = [-10**6] * self.nk; LW = [-10**6] * self.nk
    pops = self.pops; L = self.L; mk = 0; se = 0
    ends = []
    for j in seq:
        ops = pops[j]; s = 1
        for (k, c, iw, d) in ops:
            v = (LA[k] if iw else LW[k]) + c
            if v > s: s = v
        for (k, c, iw, d) in ops:
            t = s + d
            if t > LA[k]: LA[k] = t
            if iw and t > LW[k]: LW[k] = t
        e = s + L[j] - 1
        ends.append(e)
        if e > mk: mk = e
    return mk, ends
Fast.cost_parts = cost_parts
