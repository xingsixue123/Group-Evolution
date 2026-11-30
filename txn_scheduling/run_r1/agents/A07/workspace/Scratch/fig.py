import sys, random, time, math
sys.path.insert(0, '/app'); sys.path.insert(0, '/workspace/Cand/v1')
import initial_program as C
from txn_simulator import Workload
from workloads import WORKLOAD_1, WORKLOAD_2, WORKLOAD_3
NEG = -10**6
class Eng:
    """Exact makespan engine on the pairwise delay matrix, pure Python."""
    def __init__(self, D, L):
        self.D = D.tolist(); self.L = L.tolist(); n = len(self.L)
        self.Dc = [[self.D[u][v] for u in range(n)] for v in range(n)]
        self.maxin = [max(c) for c in self.Dc]; self.maxout = [max(r) for r in self.D]
    def heads_from(self, seq, s, P, start):
        """recompute s[start:], P[start:] in place (lists sized len(seq))."""
        Dc = self.Dc; maxin = self.maxin
        pm = P[start - 1] if start > 0 else NEG
        for i in range(start, len(seq)):
            v = seq[i]; col = Dc[v]; best = 1; mi = maxin[v]; j = i - 1
            while j >= 0 and P[j] + mi > best:
                x = s[j] + col[seq[j]]
                if x > best: best = x
                j -= 1
            s[i] = best
            if best > pm: pm = best
            P[i] = pm
    def tails_to(self, seq, q, Q, stop):
        """recompute q[:stop+1], Q[:stop+1] (positions stop..0)."""
        D = self.D; L = self.L; maxout = self.maxout; n = len(seq)
        qm = Q[stop + 1] if stop + 1 < n else NEG
        for i in range(stop, -1, -1):
            u = seq[i]; row = D[u]; best = L[u] - 1; mo = maxout[u]; j = i + 1
            while j < n and Q[j] + mo > best:
                x = row[seq[j]] + q[j]
                if x > best: best = x
                j += 1
            q[i] = best
            if best > qm: qm = best
            Q[i] = qm
    def full(self, seq):
        n = len(seq); s = [0]*n; P = [0]*n; q = [0]*n; Q = [0]*n
        self.heads_from(seq, s, P, 0); self.tails_to(seq, q, Q, n - 1)
        return s, P, q, Q
    def best_insert(self, seq, s, q, t, rng):
        """best position for t in seq (heads s, tails q of seq): returns p, makespan."""
        m = len(seq)
        M0 = max(a + b for a, b in zip(s, q)) if m else NEG
        Dt = self.D[t]; col = self.Dc[t]; Lt = self.L[t] - 1
        tl = [0] * (m + 1); cur = Lt; tl[m] = cur
        for j in range(m - 1, -1, -1):
            x = Dt[seq[j]] + q[j]
            if x > cur: cur = x
            tl[j] = cur
        h = 1; bestkey = None; cands = []
        for p in range(m + 1):
            if p > 0:
                x = s[p - 1] + col[seq[p - 1]]
                if x > h: h = x
            thr = h + tl[p]
            v = thr if thr > M0 else M0
            key = v * 4096 + thr
            if bestkey is None or key < bestkey: bestkey = key; cands = [p]
            elif key == bestkey: cands.append(p)
        return cands[rng.randrange(len(cands))], bestkey >> 12
def ig(E, seq, secs, rng, kmin, kmax, temp, lb):
    n = len(seq); s, P, q, Q = E.full(seq); L = E.L
    cur = max(a + b for a, b in zip(s, q)); best, bseq = cur, seq[:]
    t0 = time.time(); it = 0; hist = []
    while time.time() - t0 < secs and best > lb:
        it += 1; k = rng.randint(kmin, kmax)
        rem = set(rng.sample(range(n), k))
        rest = [t for i, t in enumerate(seq) if i not in rem]; out = [seq[i] for i in rem]; rng.shuffle(out)
        rs, rP, rq, rQ = E.full(rest)
        for t in out:
            p, c = E.best_insert(rest, rs, rq, t, rng)
            rest.insert(p, t); rs.insert(p, 0); rP.insert(p, 0); rq.insert(p, 0); rQ.insert(p, 0)
            E.heads_from(rest, rs, rP, p); E.tails_to(rest, rq, rQ, p)
        if c <= cur or rng.random() < math.exp((cur - c) / temp):
            seq, cur = rest, c
            if c < best: best, bseq = c, seq[:]; hist.append((round(time.time() - t0), c))
    return best, bseq, it, hist
if __name__ == '__main__':
    W = {'1': WORKLOAD_1, '2': WORKLOAD_2, '3': WORKLOAD_3}[sys.argv[1]]
    secs, seed, T, kmin, kmax = float(sys.argv[2]), int(sys.argv[3]), float(sys.argv[4]), int(sys.argv[5]), int(sys.argv[6])
    rng = random.Random(seed); w = Workload(W); D, L, lb = C._delay_matrix(w); n = w.num_txns
    E = Eng(D, L)
    # verify best_insert values vs C
    for _ in range(50):
        rest = rng.sample(range(n), n - 1); t = [x for x in range(n) if x not in set(rest)][0]
        s, P, q, Q = E.full(rest); p, c = E.best_insert(rest, s, q, t, rng)
        vals, thr = C._insert_all(D, L, rest, t); assert c == vals.min() and vals[p] == c and thr[p] == (vals*4096+thr).min() - 4096*c, (c, vals.min())
    seq = C._construct(D, L, n, rng)
    b, bs, it, hist = ig(E, seq, secs, rng, kmin, kmax, T, lb)
    assert w.get_opt_seq_cost(bs) == b
    print(sys.argv[1:], 'fig', b, 'it', it, hist[-4:])
