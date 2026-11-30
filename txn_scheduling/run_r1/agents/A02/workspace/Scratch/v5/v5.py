import random

from txn_simulator import Workload
from workloads import WORKLOAD_1, WORKLOAD_2, WORKLOAD_3

# EVOLVE-BLOCK-START
import time
import math
import numpy as np

_T_START = time.time()
_GLOBAL_LIMIT = 550.0     # seconds for the whole program (task limit 600)
_SEC_PER_OP = 0.25        # time budget per non-idle operation of a workload
_NEG = -10 ** 6
_TABU_SHARE = 0.4      # share of each budget for the time-space tabu phase


def _delay_matrix(workload):
    """D[u][v]: minimal start offset of v after u when u precedes v in the order
    (max over conflicting op pairs of pos_u - pos_v + 1); _NEG if no conflict.
    get_opt_seq_cost(seq) equals the longest path of this DAG (start >= 1)."""
    n = workload.num_txns
    L = np.array([t[0][3] if t else 1 for t in workload.txns], dtype=np.int64)
    by_key = {}
    for i, t in enumerate(workload.txns):
        for (o, k, p, _) in t:
            by_key.setdefault(k, []).append((i, o == "w", p))
    D = np.full((n, n), _NEG, dtype=np.int64)
    for ops in by_key.values():
        for (u, wu, q) in ops:
            for (v, wv, p) in ops:
                if u != v and (wu or wv) and q - p + 1 > D[u, v]:
                    D[u, v] = q - p + 1
    lb = int(L.max())
    for ops in by_key.values():   # writers of a key form a chain
        ws = sorted({u for (u, wu, _) in ops if wu})
        if len(ws) > 1:
            sub = D[np.ix_(ws, ws)].copy()
            np.fill_diagonal(sub, 10 ** 9)   # exclude u == v
            lb = max(lb, (len(ws) - 1) * int(sub.min()) + int(L[ws].min()))
    return D, L, lb


def _heads(D, seq):
    Dp = D[np.ix_(seq, seq)].T.copy()
    n = len(seq)
    s = np.empty(n, dtype=np.int64)
    s[0] = 1
    for i in range(1, n):
        m = (s[:i] + Dp[i, :i]).max()
        s[i] = m if m > 1 else 1
    return s


def _tails(D, L, seq):
    Dp = D[np.ix_(seq, seq)]
    n = len(seq)
    Ls = L[seq] - 1
    q = np.empty(n, dtype=np.int64)
    q[n - 1] = Ls[n - 1]
    for i in range(n - 2, -1, -1):
        m = (Dp[i, i + 1:] + q[i + 1:]).max()
        q[i] = m if m > Ls[i] else Ls[i]
    return q


def _makespan(D, L, seq):
    return int((_heads(D, seq) + L[seq] - 1).max())


def _insert_all(D, L, rest, t):
    """Exact makespan of inserting t at each position 0..len(rest) of rest, and the
    length of the longest path through t (used to break ties)."""
    m = len(rest)
    if m == 0:
        return np.array([L[t]]), np.array([L[t]])
    s = _heads(D, rest)
    q = _tails(D, L, rest)
    m0 = int((s + q).max())
    a = s + D[rest, t]
    b = D[t, rest] + q
    h = np.empty(m + 1, dtype=np.int64)
    h[0] = 1
    h[1:] = np.maximum(np.maximum.accumulate(a), 1)
    tl = np.empty(m + 1, dtype=np.int64)
    tl[m] = L[t] - 1
    tl[:m] = np.maximum(np.maximum.accumulate(b[::-1])[::-1], L[t] - 1)
    thr = h + tl
    return np.maximum(m0, thr), thr


def _best_pos(vals, thr, rng):
    key = vals * 4096 + thr
    c = np.flatnonzero(key == key.min())
    return int(c[rng.randrange(len(c))])


def _construct(D, L, n, rng):
    order = list(range(n))
    rng.shuffle(order)
    seq = [order[0]]
    for t in order[1:]:
        vals, thr = _insert_all(D, L, seq, t)
        seq.insert(_best_pos(vals, thr, rng), t)
    return seq


def _iterated_greedy(D, L, seq, cur, deadline, rng, kmin, kmax, temp, lb):
    """Destroy k random transactions, reinsert each at its best position."""
    n = len(seq)
    best, bseq = cur, seq[:]
    while time.time() < deadline and best > lb:
        k = rng.randint(kmin, kmax)
        rem = set(rng.sample(range(n), k))
        rest = [t for i, t in enumerate(seq) if i not in rem]
        out = [seq[i] for i in rem]
        rng.shuffle(out)
        for t in out:
            vals, thr = _insert_all(D, L, rest, t)
            p = _best_pos(vals, thr, rng)
            rest.insert(p, t)
        c = int(vals[p])
        if c <= cur or rng.random() < math.exp((cur - c) / temp):
            seq, cur = rest, c
            if c < best:
                best, bseq = c, seq[:]
    return best, bseq


def _order_from_starts(s, D, C):
    """An order whose list schedule starts every txn no later than s, if the pair constraints hold."""
    n = len(s)
    s = [int(x) for x in s]
    indeg = [0] * n
    succ = [[] for _ in range(n)]
    for a in range(n):
        for b in range(a + 1, n):
            if not C[a, b]:
                continue
            ab = s[b] - s[a] >= D[a, b]
            ba = s[a] - s[b] >= D[b, a]
            if ab == ba:
                e = (a, b) if (s[a], a) < (s[b], b) else (b, a)
            elif ab:
                e = (a, b)
            else:
                e = (b, a)
            succ[e[0]].append(e[1])
            indeg[e[1]] += 1
    import heapq
    h = [(s[i], i) for i in range(n) if indeg[i] == 0]
    heapq.heapify(h)
    out = []
    while h:
        _, i = heapq.heappop(h)
        out.append(i)
        for j in succ[i]:
            indeg[j] -= 1
            if indeg[j] == 0:
                heapq.heappush(h, (s[j], j))
    if len(out) < n:
        seen = set(out)
        out += sorted((i for i in range(n) if i not in seen), key=lambda i: s[i])
    return out


class _TimeTabu:
    """Tabu search on start times for a fixed makespan M (penalty = number of conflicting pairs whose starts are
    too close for either orientation); after each success M is lowered by deleting the time slot whose removal
    breaks the fewest pairs."""

    def __init__(self, D, C, lens, rng, M0):
        self.D, self.C, self.rng = D, C, rng
        self.L = np.array(lens, dtype=np.int64)
        self.n = n = len(lens)
        # tmpl[j][i, u + V0] = 1 iff starts with s_i - s_j = u violate pair (i, j): -D[i, j] < u < D[j, i]
        self.V0 = V0 = int(M0 - self.L.min() + 1)
        u = np.arange(-V0, V0 + 1)[None, :]
        self.tmpl = [((u > -D[:, j][:, None]) & (u < D[j, :][:, None]) & C[:, j][:, None]).astype(np.int32)
                     for j in range(n)]

    def setup(self, M, s):
        self.M = M
        self.smax = M - self.L + 1
        self.V = V = int(self.smax.max())
        self.vals = np.arange(1, V + 1)
        self.s = np.clip(np.array(s, dtype=np.int64), 1, self.smax)
        self.big = (self.vals[None, :] > self.smax[:, None]).astype(np.int64) * (1 << 40)
        P = np.zeros((self.n, V), dtype=np.int32)
        for j in range(self.n):
            P += self.bad(j, self.s[j])
        self.P = P

    def bad(self, j, sj):
        a = self.V0 + 1 - int(sj)
        return self.tmpl[j][:, a:a + self.V]

    def npairs(self, s):
        d = s[None, :] - s[:, None]
        ok = (d >= self.D) | (-d >= self.D.T)
        return int((self.C & ~ok).sum()) // 2

    def compress(self, s):
        """Delete the time slot t (starts > t move one earlier) that leaves the fewest violated pairs."""
        best = None
        for t in range(0, int(s.max()) + 1):
            s2 = s - (s > t)
            c = self.npairs(s2)
            if best is None or c < best[0]:
                best = (c, t)
        return s - (s > best[1])

    def run(self, t_end):
        n, rng = self.n, self.rng
        tabu = np.zeros((n, self.V), dtype=np.int64)
        ar = np.arange(n)
        it = 0
        while True:
            c = self.P[ar, self.s - 1]
            confl = np.flatnonzero(c > 0)
            if len(confl) == 0:
                return True
            it += 1
            if (it & 31) == 0 and time.time() > t_end:
                return False
            sub = self.P[confl] + self.big[confl] - c[confl][:, None]
            cand = np.where(tabu[confl] > it, 1 << 50, sub)
            cand[np.arange(len(confl)), self.s[confl] - 1] = 1 << 50
            m = cand.min()
            idx = np.argwhere(cand == m)
            a, b = idx[rng.randrange(len(idx))]
            i = confl[a]
            tabu[i, self.s[i] - 1] = it + 10 + rng.randrange(10) + int(0.6 * len(confl))
            self.P -= self.bad(i, self.s[i])
            self.s[i] = b + 1
            self.P += self.bad(i, b + 1)


def _tabu_squeeze(D, L, seq, t_end, rng):
    """Lower the makespan of seq by tabu search on start times at a fixed makespan, lowered by one after each
    success; every result is re-costed exactly (longest path).  Returns (makespan, order, whether the start-time
    model reproduced its schedules)."""
    C = D > _NEG
    Dz = np.where(C, D, 0)
    best_seq = list(seq)
    best = _makespan(D, L, best_seq)
    n = len(seq)

    def starts_of(order):
        h = _heads(D, order)
        s = np.empty(n, dtype=np.int64)
        s[np.array(order)] = h
        return s

    s = starts_of(best_seq)
    tt = _TimeTabu(Dz, C, L, rng, best)
    while time.time() < t_end:
        M = best - 1
        tt.setup(M, s)
        tt.s = np.clip(tt.compress(np.array(s)), 1, tt.smax)
        tt.setup(M, tt.s)
        if not tt.run(t_end):
            break
        order = _order_from_starts(tt.s, Dz, C)
        real = _makespan(D, L, order)
        if real > M:
            return best, best_seq, False
        best, best_seq = real, order
        s = starts_of(order)
    return best, best_seq, True


def get_best_schedule(workload, num_seqs):
    rng = random.Random()
    t0 = time.time()
    n = workload.num_txns
    if n <= 1:
        seq = list(range(n))
        return (workload.get_opt_seq_cost(seq) if n else 0), seq
    D, L, lb = _delay_matrix(workload)
    n_ops = sum(len(t) for t in workload.txns)
    budget = min(_SEC_PER_OP * n_ops, _T_START + _GLOBAL_LIMIT - t0)
    end = t0 + max(budget, 1.0)
    kmin, kmax = max(2, n // 25), max(4, n // 10)
    best, bseq = None, None
    # restarts: short runs from fresh constructions, then continue the best
    n_restarts = 6
    for r in range(n_restarts):
        if time.time() >= end:
            break
        seq = _construct(D, L, n, rng)
        cur = _makespan(D, L, seq)
        sub_end = min(end, time.time() + 0.5 * budget / n_restarts)
        c, s = _iterated_greedy(D, L, seq, cur, sub_end, rng, kmin, kmax, 0.35, lb)
        if best is None or c < best:
            best, bseq = c, s
        if best <= lb:
            break
    # iterated greedy until the tabu phase, then time-space tabu squeeze; if the start-time model does not
    # reproduce its schedules on this workload, the iterated greedy continues instead
    ig_end = end - _TABU_SHARE * budget
    best, bseq = _iterated_greedy(D, L, bseq, best, ig_end, rng, kmin, kmax, 0.35, lb)
    if best > lb and time.time() < end:
        b, s, exact = _tabu_squeeze(D, L, bseq, end, rng)
        if b < best:
            best, bseq = b, s
        if not exact:
            best, bseq = _iterated_greedy(D, L, bseq, best, end, rng, kmin, kmax, 0.35, lb)
    return workload.get_opt_seq_cost(bseq), bseq

# EVOLVE-BLOCK-END

def get_random_costs():
    workload_size = 100
    workload = Workload(WORKLOAD_1)

    makespan1, schedule1 = get_best_schedule(workload, 10)
    cost1 = workload.get_opt_seq_cost(schedule1)

    workload2 = Workload(WORKLOAD_2)
    makespan2, schedule2 = get_best_schedule(workload2, 10)
    cost2 = workload2.get_opt_seq_cost(schedule2)

    workload3 = Workload(WORKLOAD_3)
    makespan3, schedule3 = get_best_schedule(workload3, 10)
    cost3 = workload3.get_opt_seq_cost(schedule3)
    print(cost1, cost2, cost3)
    return cost1 + cost2 + cost3, [schedule1, schedule2, schedule3]


if __name__ == "__main__":
    makespan, schedule = get_random_costs()
    print(f"Makespan: {makespan}")
