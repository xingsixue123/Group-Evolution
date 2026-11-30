import numpy as np
from engine import Engine as _E0, BIG

class Engine2(_E0):
    def __init__(self, wl):
        super().__init__(wl)
        nk1 = self.nk + 1
        self.KK = np.concatenate([self.K, self.K + nk1], axis=1)
        self.CC = np.concatenate([self.CW, self.CR], axis=1)
        self.UU = np.concatenate([self.UA, self.UW], axis=1)

    def probe_multi(self, P, X):
        m = len(P); q = len(X); nk1 = self.nk + 1
        B = (m + 1) * q
        S = np.zeros((B, 2 * nk1), dtype=np.int64)
        ms = np.zeros(B, dtype=np.int64)
        se = np.zeros(B, dtype=np.int64)
        KK, CC, UU, Lm1 = self.KK, self.CC, self.UU, self.Lm1
        Xa = np.asarray(X, dtype=np.int64)
        KX, CX, UX, LX = KK[Xa], CC[Xa], UU[Xa], Lm1[Xa]
        qr = np.arange(q)[:, None]
        Sb = np.zeros(2 * nk1, dtype=np.int64)
        msb = 0; seb = 0
        for t in range(m + 1):
            lo = t * q; hi = lo + q
            S[lo:hi] = Sb
            ms[lo:hi] = msb
            se[lo:hi] = seb
            if t > 0:
                tx = P[t - 1]
                Kt = KK[tx]
                Sa = S[:lo]
                g = Sa[:, Kt]
                s = np.maximum((g + CC[tx]).max(1), 1)
                Sa[:, Kt] = np.maximum(g, s[:, None] + UU[tx])
                e = s + Lm1[tx]
                np.maximum(ms[:lo], e, out=ms[:lo])
                se[:lo] += e
            Sx = S[lo:hi]
            g = Sx[qr, KX]
            s = np.maximum((g + CX).max(1), 1)
            Sx[qr, KX] = np.maximum(g, s[:, None] + UX)
            e = s + LX
            np.maximum(ms[lo:hi], e, out=ms[lo:hi])
            se[lo:hi] += e
            if t < m:
                tx = P[t]
                Kt = KK[tx]
                g = Sb[Kt]
                s = max(1, int((g + CC[tx]).max()))
                Sb[Kt] = np.maximum(g, s + UU[tx])
                e = s + int(Lm1[tx])
                if e > msb: msb = e
                seb += e
        return ms.reshape(m + 1, q).T, se.reshape(m + 1, q).T
