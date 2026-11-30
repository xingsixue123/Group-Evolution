"""Fixed-span CSP on start times (TabuCol-style) for the txn scheduling cost model."""
import sys, random, time, pickle
sys.path.insert(0, '/workspace/Scratch'); sys.path.insert(0, '/app')
import numpy as np
from core import Fast
from model import pair_weights

class TimeCSP:
    def __init__(self, Wm, L, Hmax):
        n = len(L); self.n = n; self.L = np.array(L); self.Hmax = Hmax
        G = 2 * Hmax + 1; self.G = G
        T = np.zeros((n, n, G), np.int16)   # T[i][j, Hmax + d] = 1 if s_j - s_i = d is forbidden
        for i in range(n):
            for j in range(n):
                if i == j or Wm[i][j] is None: continue
                lo = -Wm[j][i] + 1; hi = Wm[i][j] - 1
                lo = max(lo, -Hmax); hi = min(hi, Hmax)
                if lo <= hi: T[i, j, Hmax + lo: Hmax + hi + 1] = 1
        self.T = T

    def contrib(self, i, a, H):
        # rows j, cols t=1..H : forbidden for j given s_i = a
        o = self.Hmax + 1 - a
        return self.T[i][:, o: o + H]

    def solve(self, s0, M, tlimit, rng, tenure=(10, 10), log=False):
        n = self.n; H = M - int(self.L.max()) + 1     # all L equal in W1; general: per-txn upper limit
        ub = M - self.L + 1                            # s_i in [1, ub_i]
        s = np.clip(np.array(s0), 1, ub)
        Gam = np.zeros((n, H), np.int32)
        for i in range(n): Gam += self.contrib(i, s[i], H)
        # forbid values beyond ub_i
        big = 10**6
        mask_ub = np.zeros((n, H), np.int32)
        for i in range(n): mask_ub[i, ub[i]:] = big
        tabu = np.zeros((n, H), np.int64)
        cur = int(Gam[np.arange(n), s - 1].sum()) // 2
        best = cur; bs = s.copy(); it = 0; t0 = time.time()
        while cur > 0 and time.time() - t0 < tlimit:
            it += 1
            g = Gam[np.arange(n), s - 1]
            conf = np.flatnonzero(g > 0)
            D = Gam[conf] + mask_ub[conf] - g[conf][:, None]
            D[np.arange(len(conf)), s[conf] - 1] = big
            tb = tabu[conf] > it
            Dn = np.where(tb, big, D)
            m = Dn.min()
            asp = D.min()
            if cur + asp < best and asp < m:
                m = asp; Dn = D
            cand = np.argwhere(Dn == m)
            r, t = cand[rng.randrange(len(cand))]
            j = conf[r]; old = s[j]; new = t + 1
            Gam -= self.contrib(j, old, H); Gam += self.contrib(j, new, H)
            s[j] = new; cur += int(m)
            tabu[j, old - 1] = it + tenure[0] + rng.randrange(tenure[1]) + len(conf)
            if cur < best:
                best = cur; bs = s.copy()
                if log: print(f'  {time.time()-t0:.1f}s it {it} conflicts {cur}', flush=True)
        return best, bs, it

def to_order(s, Wm):
    """topological order of the orientation induced by start times (ties/both-allowed: by start time)."""
    n = len(s); idx = sorted(range(n), key=lambda i: s[i])
    return idx   # simple: sort by start time; verified by the simulator afterwards

if __name__ == '__main__':
    from txn_simulator import Workload
    from workloads import *
    w = Workload(WORKLOAD_1); f = Fast(w); Wm, L = pair_weights(w)
    start = pickle.load(open('/workspace/Scratch/w1_good.pkl', 'rb'))
    # start times of the order
    st = {}
    for idx, j in enumerate(start):
        st[j] = max([1] + [st[i] + Wm[i][j] for i in start[:idx]])
    print('start makespan', f.cost(start))
    csp = TimeCSP(Wm, L, 200)
    rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 0)
    s = np.array([st[i] for i in range(100)])
    for M in range(155, 140, -1):
        H = M - 15
        s = np.minimum(s, H)  # squash the top
        t = time.time()
        c, bs, it = csp.solve(s, M, 120, rng, log=False)
        order = to_order(bs, Wm)
        print('M', M, 'conflicts', c, 'iters', it, f'{time.time()-t:.1f}s', 'order makespan', f.cost(order), flush=True)
        if c > 0: break
        s = bs

def topo_order(s, Wm):
    """Kahn's algorithm on the orientation induced by start times; returns (order, ok)."""
    import heapq
    n = len(s); indeg = [0] * n; succ = [[] for _ in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            if Wm[i][j] is None: continue
            d = s[j] - s[i]
            a = d >= Wm[i][j]; b = -d >= Wm[j][i]
            if a and (not b or s[i] <= s[j]): succ[i].append(j); indeg[j] += 1
            elif b: succ[j].append(i); indeg[i] += 1
            else:  # violated: orient by time
                if s[i] <= s[j]: succ[i].append(j); indeg[j] += 1
                else: succ[j].append(i); indeg[i] += 1
    h = [(s[i], i) for i in range(n) if indeg[i] == 0]; heapq.heapify(h); out = []
    while h:
        _, i = heapq.heappop(h); out.append(i)
        for j in succ[i]:
            indeg[j] -= 1
            if indeg[j] == 0: heapq.heappush(h, (s[j], j))
    ok = len(out) == n
    if not ok:
        rest = sorted(set(range(n)) - set(out), key=lambda i: s[i]); out += rest
    return out, ok
