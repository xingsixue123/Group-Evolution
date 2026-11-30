"""Weighted (breakout) min-conflicts tabu on start times."""
import sys, random, time
sys.path.insert(0, '/workspace/Scratch'); sys.path.insert(0, '/app')
import numpy as np
from tcol import topo_order

class WCSP:
    def __init__(self, Wm, L, Hmax=200):
        n = len(L); self.n = n; self.L = np.array(L); self.Hmax = Hmax; G = 2 * Hmax + 1
        T = np.zeros((n, n, G), np.int32)
        for i in range(n):
            for j in range(n):
                if i == j or Wm[i][j] is None: continue
                lo = max(-Wm[j][i] + 1, -Hmax); hi = min(Wm[i][j] - 1, Hmax)
                if lo <= hi: T[i, j, Hmax + lo: Hmax + hi + 1] = 1
        self.T = T
        self.Wm = Wm

    def sl(self, i, a, H):
        o = self.Hmax + 1 - a
        return self.T[i][:, o: o + H]

    def solve(self, s0, M, tlimit, rng, tenure=7, wlimit=None):
        n = self.n; H = M - int(self.L.min()) + 1; ub = M - self.L + 1
        s = np.clip(np.array(s0), 1, ub)
        wt = np.ones((n, n), np.int32)
        big = 10**8
        mask_ub = np.zeros((n, H), np.int64)
        for i in range(n): mask_ub[i, ub[i]:] = big
        Gam = np.zeros((n, H), np.int64)   # weighted
        Cnt = np.zeros((n, H), np.int64)   # unweighted
        for i in range(n):
            x = self.sl(i, s[i], H); Cnt += x; Gam += x * wt[i][:, None]
        ar = np.arange(n)
        tabu = np.zeros((n, H), np.int64)
        def nconf(): return int(Cnt[ar, s - 1].sum()) // 2
        cur = nconf(); best = cur; bs = s.copy(); it = 0; t0 = time.time()
        while cur > 0 and time.time() - t0 < tlimit:
            it += 1
            g = Gam[ar, s - 1]
            conf = np.flatnonzero(Cnt[ar, s - 1] > 0)
            D = Gam[conf] + mask_ub[conf] - g[conf][:, None]
            D[np.arange(len(conf)), s[conf] - 1] = big
            D = np.where(tabu[conf] > it, big, D)
            m = D.min()
            if m >= 0:
                # breakout: raise weights of violated pairs
                for j in conf:
                    for i in conf:
                        if i < j:
                            d = s[j] - s[i]
                            if not (d >= self.Wm[i][j] or -d >= self.Wm[j][i]):
                                wt[i, j] += 1; wt[j, i] += 1
                                Gam[j] += self.sl(i, s[i], H)[j]; Gam[i] += self.sl(j, s[j], H)[i]
                if m > 0: continue
            cand = np.argwhere(D == m)
            r, t = cand[rng.randrange(len(cand))]
            j = conf[r]; old = s[j]; new = t + 1
            xo = self.sl(j, old, H); xn = self.sl(j, new, H)
            Cnt -= xo; Cnt += xn
            wj = wt[j][:, None]; Gam -= xo * wj; Gam += xn * wj
            s[j] = new
            tabu[j, old - 1] = it + tenure + rng.randrange(tenure)
            cur = nconf()
            if cur < best: best = cur; bs = s.copy()
        return best, bs, it

if __name__ == '__main__':
    from core import Fast
    from model import pair_weights
    from txn_simulator import Workload
    from workloads import *
    w = Workload(WORKLOAD_1); f = Fast(w); Wm, L = pair_weights(w)
    csp = WCSP(Wm, L); rng = random.Random(int(sys.argv[1]))
    M = 165; s = np.array([rng.randint(1, M - 15) for _ in range(100)])
    T0 = time.time()
    while M > 130 and time.time() - T0 < float(sys.argv[2]):
        t = time.time(); c, bs, it = csp.solve(s, M, float(sys.argv[3]), rng)
        order, ok = topo_order(bs, Wm)
        print('M', M, 'conflicts', c, 'iters', it, f'{time.time()-t:.1f}s', 'acyclic', ok, 'order mk', f.cost(order), flush=True)
        if c > 0: break
        s = bs.copy(); M -= 1; s = np.minimum(s, M - 15)
