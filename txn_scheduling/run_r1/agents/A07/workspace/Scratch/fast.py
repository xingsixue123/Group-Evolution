import sys, random, time
import numpy as np
sys.path.insert(0, '/app'); sys.path.insert(0, '/workspace/Cand/v1')
import initial_program as C
from txn_simulator import Workload
from workloads import WORKLOAD_1, WORKLOAD_2, WORKLOAD_3

class Ev:
    def __init__(self, D, L):
        self.D = D.tolist(); self.L = L.tolist()
        n = len(self.L)
        self.Dc = [[self.D[u][v] for u in range(n)] for v in range(n)]  # Dc[v][u] = D[u][v]
        self.maxin = [max(col) for col in self.Dc]
        self.maxout = [max(row) for row in self.D]
    def heads(self, seq):
        Dc = self.Dc; s = []; P = []; pm = -10**9
        for i, v in enumerate(seq):
            col = Dc[v]; best = 1; mi = self.maxin[v]
            j = i - 1
            while j >= 0 and P[j] + mi > best:
                x = s[j] + col[seq[j]]
                if x > best: best = x
                j -= 1
            s.append(best)
            if best > pm: pm = best
            P.append(pm)
        return s
    def tails(self, seq):
        D = self.D; L = self.L; n = len(seq); q = [0] * n; Q = [0] * n; qm = -10**9
        for i in range(n - 1, -1, -1):
            u = seq[i]; row = D[u]; best = L[u] - 1; mo = self.maxout[u]
            j = i + 1
            while j < n and Q[j] + mo > best:
                x = row[seq[j]] + q[j]
                if x > best: best = x
                j += 1
            q[i] = best
            if best > qm: qm = best
            Q[i] = qm
        return q
    def makespan(self, seq):
        s = self.heads(seq); L = self.L
        return max(x + L[v] - 1 for x, v in zip(s, seq))

if __name__ == '__main__':
    for W in (WORKLOAD_1, WORKLOAD_2, WORKLOAD_3):
        w = Workload(W); D, L, lb = C._delay_matrix(w); E = Ev(D, L); rng = random.Random(3); bad = 0
        for _ in range(300):
            seq = rng.sample(range(100), rng.randint(1, 100))
            if E.heads(seq) != C._heads(D, seq).tolist(): bad += 1
            if E.tails(seq) != C._tails(D, L, seq).tolist(): bad += 1
        # also test on a good solution
        seq = C._construct(D, L, 100, rng)
        if E.heads(seq) != C._heads(D, seq).tolist() or E.tails(seq) != C._tails(D, L, seq).tolist(): bad += 1
        t0 = time.perf_counter()
        for _ in range(500): E.heads(seq); E.tails(seq)
        t1 = time.perf_counter()
        for _ in range(500): C._heads(D, seq); C._tails(D, L, seq)
        t2 = time.perf_counter()
        print('bad', bad, 'py us', (t1-t0)/500*1e6, 'np us', (t2-t1)/500*1e6)
