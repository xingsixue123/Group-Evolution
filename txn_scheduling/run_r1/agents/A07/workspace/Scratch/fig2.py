import sys, random, time, math
from fig import *
class EngS(Eng):
    """sparse variant: iterate conflicting neighbours only."""
    def __init__(self, D, L):
        super().__init__(D, L); n = len(self.L)
        self.pl = [[(u, self.D[u][v]) for u in range(n) if self.D[u][v] > NEG] for v in range(n)]
        self.sl = [[(v, self.D[u][v]) for v in range(n) if self.D[u][v] > NEG] for u in range(n)]
    def heads_from(self, seq, s, P, start):
        pos = {v: i for i, v in enumerate(seq)}; pl = self.pl
        for i in range(start, len(seq)):
            best = 1
            for (u, d) in pl[seq[i]]:
                j = pos.get(u)
                if j is not None and j < i:
                    x = s[j] + d
                    if x > best: best = x
            s[i] = best
    def tails_to(self, seq, q, Q, stop):
        pos = {v: i for i, v in enumerate(seq)}; sl = self.sl; L = self.L
        for i in range(stop, -1, -1):
            u = seq[i]; best = L[u] - 1
            for (v, d) in sl[u]:
                j = pos.get(v)
                if j is not None and j > i:
                    x = d + q[j]
                    if x > best: best = x
            q[i] = best
if __name__ == '__main__':
    W = {'1': WORKLOAD_1, '2': WORKLOAD_2, '3': WORKLOAD_3}[sys.argv[1]]
    secs, seed, T, kmin, kmax = float(sys.argv[2]), int(sys.argv[3]), float(sys.argv[4]), int(sys.argv[5]), int(sys.argv[6])
    rng = random.Random(seed); w = Workload(W); D, L, lb = C._delay_matrix(w); n = w.num_txns
    E = EngS(D, L)
    for _ in range(50):
        rest = rng.sample(range(n), n - 1); t = [x for x in range(n) if x not in set(rest)][0]
        s, P, q, Q = E.full(rest); p, c = E.best_insert(rest, s, q, t, rng)
        vals, thr = C._insert_all(D, L, rest, t); assert c == vals.min() and vals[p] == c
        assert s == C._heads(D, rest).tolist() and q == C._tails(D, L, rest).tolist()
    seq = C._construct(D, L, n, rng)
    b, bs, it, hist = ig(E, seq, secs, rng, kmin, kmax, T, lb)
    assert w.get_opt_seq_cost(bs) == b
    print(sys.argv[1:], 'figS', b, 'it', it, hist[-4:])
