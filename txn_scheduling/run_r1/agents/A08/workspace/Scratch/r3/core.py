import numpy as np

class Prep:
    """Per-key state model of Workload.get_opt_seq_cost."""
    def __init__(self, workload):
        self.n = workload.num_txns
        kid = {}
        self.ops = []   # per txn: list of (k, isw, off)
        self.L = []
        for t in workload.txns:
            lst = []
            for (o, k, p, ln) in t:
                if k not in kid: kid[k] = len(kid)
                lst.append((kid[k], o == 'w', p - 1))
            lst.sort(key=lambda z: z[2])
            self.ops.append(lst)
            self.L.append(t[0][3] if t else 0)
        self.K = len(kid)
        n, K = self.n, self.K
        m = max(len(x) for x in self.ops)
        D = K  # dummy column
        self.m = m
        self.KA = np.full((n, m), D, dtype=np.int64)   # key for access update/read
        self.KW = np.full((n, m), D + 1, dtype=np.int64)   # key for write-update (sink column for reads)
        self.OFF = np.zeros((n, m), dtype=np.int64)
        self.ISW = np.zeros((n, m), dtype=bool)
        for i, lst in enumerate(self.ops):
            for j, (k, w, o) in enumerate(lst):
                self.KA[i, j] = k; self.OFF[i, j] = o; self.ISW[i, j] = w
                if w: self.KW[i, j] = k
        self.Lv = np.array(self.L, dtype=np.int64)
        self.NEG = -10**9

    def eval(self, seq):
        NEG = self.NEG
        mw = [NEG] * self.K; ma = [NEG] * self.K
        M = 0; ops = self.ops; L = self.L
        for j in seq:
            s = 1
            oj = ops[j]
            for (k, w, o) in oj:
                v = (ma[k] if w else mw[k]) + 1 - o
                if v > s: s = v
            for (k, w, o) in oj:
                t = s + o
                if t > ma[k]: ma[k] = t
                if w and t > mw[k]: mw[k] = t
            e = s + L[j] - 1
            if e > M: M = e
        return M

    def state0(self, P=1):
        mw = np.full((P, self.K + 2), self.NEG, dtype=np.int64)
        ma = np.full((P, self.K + 2), self.NEG, dtype=np.int64)
        return mw, ma, np.zeros(P, dtype=np.int64)

    def batch_run(self, mw, ma, M, cols):
        """Advance P states (in place) by appending txns cols[:, t] for each t. cols: (P, T) int array."""
        P = mw.shape[0]
        rows = np.arange(P)[:, None]
        for t in range(cols.shape[1]):
            c = cols[:, t]
            KA = self.KA[c]; KW = self.KW[c]; OFF = self.OFF[c]; ISW = self.ISW[c]
            src = np.where(ISW, ma[rows, KA], mw[rows, KA])
            s = np.maximum((src + 1 - OFF).max(1), 1)
            tt = s[:, None] + OFF
            ma[rows, KA] = np.maximum(ma[rows, KA], tt)
            mw[rows, KW] = np.maximum(mw[rows, KW], tt)
            np.maximum(M, s + self.Lv[c] - 1, out=M)
        return M
