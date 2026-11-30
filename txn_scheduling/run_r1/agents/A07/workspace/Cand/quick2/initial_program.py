import random

from txn_simulator import Workload
from workloads import WORKLOAD_1, WORKLOAD_2, WORKLOAD_3

# EVOLVE-BLOCK-START
import time
import math

_T_START = time.time()
_GLOBAL_LIMIT = 555.0     # seconds for the whole program (task limit 600)
_SEC_PER_OP = 0.01        # time budget per non-idle operation of a workload
_NEG = -10 ** 6


def _delay_matrix(workload):
    """D[u][v]: minimal start offset of v after u when u precedes v in the order
    (max over conflicting op pairs of pos_u - pos_v + 1); _NEG if no conflict.
    get_opt_seq_cost(seq) equals the longest path of this DAG (starts >= 1)
    plus the length of its last transaction."""
    n = workload.num_txns
    L = [t[0][3] if t else 1 for t in workload.txns]
    by_key = {}
    for i, t in enumerate(workload.txns):
        for (o, k, p, _) in t:
            by_key.setdefault(k, []).append((i, o == "w", p))
    D = [[_NEG] * n for _ in range(n)]
    for ops in by_key.values():
        for (u, wu, q) in ops:
            Du = D[u]
            for (v, wv, p) in ops:
                if u != v and (wu or wv) and q - p + 1 > Du[v]:
                    Du[v] = q - p + 1
    lb = max(L)
    for ops in by_key.values():   # the writers of a key are pairwise in conflict
        ws = sorted({u for (u, wu, _) in ops if wu})
        if len(ws) > 1:
            dmin = min(D[u][v] for u in ws for v in ws if u != v)
            lb = max(lb, (len(ws) - 1) * dmin + min(L[u] for u in ws))
    return D, L, lb


class _Engine:
    """Exact makespan computations on the delay DAG of an order.
    heads s[i]: earliest start of seq[i]; tails q[i]: longest path from the start
    of seq[i] to the end of the schedule; makespan = max(s[i] + q[i])."""

    def __init__(self, D, L):
        n = len(L)
        self.D, self.L = D, L
        self.Dc = [[D[u][v] for u in range(n)] for v in range(n)]
        self.maxin = [max(c) for c in self.Dc]
        self.maxout = [max(r) for r in D]
        edges = sum(1 for u in range(n) for v in range(n) if u != v and D[u][v] > _NEG)
        self.sparse = edges < 0.5 * n * (n - 1)
        self.pl = [[(u, D[u][v]) for u in range(n) if D[u][v] > _NEG] for v in range(n)]
        self.sl = [[(v, D[u][v]) for v in range(n) if D[u][v] > _NEG] for u in range(n)]

    def heads_from(self, seq, s, P, start):
        """Recompute s[i] (and P[i] = max(s[:i+1])) for i >= start."""
        if self.sparse:
            pos = {v: i for i, v in enumerate(seq)}
            pl = self.pl
            for i in range(start, len(seq)):
                best = 1
                for (u, d) in pl[seq[i]]:
                    j = pos.get(u)
                    if j is not None and j < i and s[j] + d > best:
                        best = s[j] + d
                s[i] = best
            return
        Dc, maxin = self.Dc, self.maxin
        pm = P[start - 1] if start > 0 else _NEG
        for i in range(start, len(seq)):
            v = seq[i]
            col = Dc[v]
            mi = maxin[v]
            best = 1
            j = i - 1
            while j >= 0 and P[j] + mi > best:   # no earlier txn can bind
                x = s[j] + col[seq[j]]
                if x > best:
                    best = x
                j -= 1
            s[i] = best
            if best > pm:
                pm = best
            P[i] = pm

    def tails_to(self, seq, q, Q, stop):
        """Recompute q[i] (and Q[i] = max(q[i:])) for i <= stop."""
        L, n = self.L, len(seq)
        if self.sparse:
            pos = {v: i for i, v in enumerate(seq)}
            sl = self.sl
            for i in range(stop, -1, -1):
                u = seq[i]
                best = L[u] - 1
                for (v, d) in sl[u]:
                    j = pos.get(v)
                    if j is not None and j > i and d + q[j] > best:
                        best = d + q[j]
                q[i] = best
            return
        D, maxout = self.D, self.maxout
        qm = Q[stop + 1] if stop + 1 < n else _NEG
        for i in range(stop, -1, -1):
            u = seq[i]
            row = D[u]
            mo = maxout[u]
            best = L[u] - 1
            j = i + 1
            while j < n and Q[j] + mo > best:
                x = row[seq[j]] + q[j]
                if x > best:
                    best = x
                j += 1
            q[i] = best
            if best > qm:
                qm = best
            Q[i] = qm

    def full(self, seq):
        n = len(seq)
        s, P, q, Q = [0] * n, [0] * n, [0] * n, [0] * n
        if n:
            self.heads_from(seq, s, P, 0)
            self.tails_to(seq, q, Q, n - 1)
        return s, P, q, Q

    def makespan(self, seq):
        s, _, q, _ = self.full(seq)
        return max(a + b for a, b in zip(s, q))

    def best_insert(self, seq, s, q, t, rng):
        """Exact best position for t in seq. Inserting at p gives makespan
        max(M(seq), h_p + tl_p): heads before p and tails after p do not change.
        Ties go to the shortest longest path through t (h_p + tl_p), then random."""
        m = len(seq)
        M0 = max(a + b for a, b in zip(s, q)) if m else _NEG
        Dt, col = self.D[t], self.Dc[t]
        tl = [0] * (m + 1)
        cur = self.L[t] - 1
        tl[m] = cur
        for j in range(m - 1, -1, -1):
            x = Dt[seq[j]] + q[j]
            if x > cur:
                cur = x
            tl[j] = cur
        h = 1
        bestkey = None
        cands = []
        for p in range(m + 1):
            if p > 0:
                x = s[p - 1] + col[seq[p - 1]]
                if x > h:
                    h = x
            thr = h + tl[p]
            key = (thr if thr > M0 else M0) * 4096 + thr
            if bestkey is None or key < bestkey:
                bestkey = key
                cands = [p]
            elif key == bestkey:
                cands.append(p)
        return cands[rng.randrange(len(cands))], bestkey >> 12


def _construct(E, n, rng):
    order = list(range(n))
    rng.shuffle(order)
    seq = []
    s, P, q, Q = [], [], [], []
    for t in order:
        p, c = E.best_insert(seq, s, q, t, rng)
        seq.insert(p, t)
        for a in (s, P, q, Q):
            a.insert(p, 0)
        E.heads_from(seq, s, P, p)
        E.tails_to(seq, q, Q, p)
    return seq, c


def _iterated_greedy(E, seq, cur, deadline, rng, kmin, kmax, temp, lb):
    """Remove k random transactions, reinsert each at its best position;
    Metropolis acceptance on the makespan."""
    n = len(seq)
    best, bseq = cur, seq[:]
    while best > lb and time.time() < deadline:
        k = rng.randint(kmin, kmax)
        rem = set(rng.sample(range(n), k))
        rest = [t for i, t in enumerate(seq) if i not in rem]
        out = [seq[i] for i in rem]
        rng.shuffle(out)
        s, P, q, Q = E.full(rest)
        for t in out:
            p, c = E.best_insert(rest, s, q, t, rng)
            rest.insert(p, t)
            for a in (s, P, q, Q):
                a.insert(p, 0)
            E.heads_from(rest, s, P, p)
            E.tails_to(rest, q, Q, p)
        if c <= cur or rng.random() < math.exp((cur - c) / temp):
            seq, cur = rest, c
            if c < best:
                best, bseq = c, seq[:]
    return best, bseq


def get_best_schedule(workload, num_seqs):
    rng = random.Random()
    t0 = time.time()
    n = workload.num_txns
    if n <= 1:
        seq = list(range(n))
        return (workload.get_opt_seq_cost(seq) if n else 0), seq
    D, L, lb = _delay_matrix(workload)
    E = _Engine(D, L)
    n_ops = sum(len(t) for t in workload.txns)
    budget = max(1.0, min(_SEC_PER_OP * n_ops, _T_START + _GLOBAL_LIMIT - t0))
    end = t0 + budget
    kmin, kmax = max(2, n // 25), max(4, n // 10)
    best, bseq = None, None
    # restarts: short runs from fresh constructions, then continue the best
    n_restarts = 6
    for r in range(n_restarts):
        if time.time() >= end:
            break
        seq, cur = _construct(E, n, rng)
        sub_end = min(end, time.time() + 0.5 * budget / n_restarts)
        c, s = _iterated_greedy(E, seq, cur, sub_end, rng, kmin, kmax, 0.35, lb)
        if best is None or c < best:
            best, bseq = c, s
        if best <= lb:
            break
    best, bseq = _iterated_greedy(E, bseq, best, end, rng, kmin, kmax, 0.35, lb)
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
