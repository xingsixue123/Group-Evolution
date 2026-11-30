import random

from txn_simulator import Workload
from workloads import WORKLOAD_1, WORKLOAD_2, WORKLOAD_3

# EVOLVE-BLOCK-START

import math
import time as _time

_T_IMPORT = _time.time()
_TOTAL_BUDGET = 530.0          # seconds for all calls of this process (task limit 600 s)
_CALLS = [0]
_SHARES = (0.62, 0.30, 1.0)    # share of the remaining budget for the 1st, 2nd, 3rd+ call (early stop returns time)
_NEG = -(1 << 30)


def _prep(workload):
    kid = {}
    T = []
    lens = []
    for ops in workload.txns:
        L = ops[0][3] if ops else 0
        lst = []
        for (ty, key, pos, _) in ops:
            if key not in kid:
                kid[key] = len(kid)
            lst.append((kid[key], pos - 1, ty == 'w'))
        T.append(tuple(lst))
        lens.append(L)
    return T, lens, len(kid)


def _cost(T, lens, K, seq):
    A = [-1] * K
    Wt = [-1] * K
    M = 0
    for t in seq:
        ops = T[t]
        s = 0
        for k, p, w in ops:
            b = (A[k] if w else Wt[k]) + 1 - p
            if b > s:
                s = b
        for k, p, w in ops:
            x = s + p
            if x > A[k]:
                A[k] = x
            if w and x > Wt[k]:
                Wt[k] = x
        e = s + lens[t]
        if e > M:
            M = e
    return M


class _Seq:
    """An order with per-prefix key states, for re-evaluation from a position."""

    def __init__(self, T, lens, K, seq):
        self.T, self.lens, self.K = T, lens, K
        self.set(seq, 0)

    def set(self, seq, lo):
        T, lens = self.T, self.lens
        n = len(seq)
        if lo == 0:
            self.seq = list(seq)
            self.SA = [None] * (n + 1)
            self.SW = [None] * (n + 1)
            self.SM = [0] * (n + 1)
            A = [-1] * self.K
            Wt = [-1] * self.K
            M = 0
        else:
            self.seq[lo:] = seq[lo:]
            A = self.SA[lo][:]
            Wt = self.SW[lo][:]
            M = self.SM[lo]
        SA, SW, SM = self.SA, self.SW, self.SM
        for i in range(lo, n):
            SA[i] = A[:]
            SW[i] = Wt[:]
            SM[i] = M
            t = seq[i]
            ops = T[t]
            s = 0
            for k, p, w in ops:
                b = (A[k] if w else Wt[k]) + 1 - p
                if b > s:
                    s = b
            for k, p, w in ops:
                x = s + p
                if x > A[k]:
                    A[k] = x
                if w and x > Wt[k]:
                    Wt[k] = x
            e = s + lens[t]
            if e > M:
                M = e
        SA[n] = A
        SW[n] = Wt
        SM[n] = M
        self.M = M
        return M

    def eval_from(self, seq, lo, bound):
        """Makespan of seq (equal to self.seq before lo); returns early once it reaches bound."""
        T, lens = self.T, self.lens
        A = self.SA[lo][:]
        Wt = self.SW[lo][:]
        M = self.SM[lo]
        for i in range(lo, len(seq)):
            t = seq[i]
            ops = T[t]
            s = 0
            for k, p, w in ops:
                b = (A[k] if w else Wt[k]) + 1 - p
                if b > s:
                    s = b
            for k, p, w in ops:
                x = s + p
                if x > A[k]:
                    A[k] = x
                if w and x > Wt[k]:
                    Wt[k] = x
            e = s + lens[t]
            if e > M:
                M = e
                if M >= bound:
                    return M
        return M


def _order_sa(T, lens, K, init, deadline, rng, t0, t1, stall=None, target=0):
    """Simulated annealing over orders: relocate, swap and block moves; temperature by elapsed time."""
    n = len(init)
    S = _Seq(T, lens, K, init)
    cur = S.M
    best = cur
    bseq = S.seq[:]
    start = _time.time()
    span = max(1e-3, deadline - start)
    temp = t0
    it = 0
    last_imp = start
    while True:
        if (it & 255) == 0:
            now = _time.time()
            if now >= deadline or best <= target or (stall is not None and now - last_imp > stall):
                break
            temp = t0 * (t1 / t0) ** min(1.0, (now - start) / span)
        it += 1
        seq = S.seq[:]
        r = rng.random()
        if r < 0.6:
            i = rng.randrange(n)
            j = rng.randrange(n)
            if i == j:
                continue
            x = seq.pop(i)
            seq.insert(j, x)
            lo = i if i < j else j
        elif r < 0.8:
            i = rng.randrange(n)
            j = rng.randrange(n)
            if i == j:
                continue
            seq[i], seq[j] = seq[j], seq[i]
            lo = i if i < j else j
        else:
            L = rng.randint(2, 6)
            if L >= n:
                continue
            i = rng.randrange(n - L + 1)
            blk = seq[i:i + L]
            del seq[i:i + L]
            j = rng.randrange(len(seq) + 1)
            seq[j:j] = blk
            lo = i if i < j else j
        thr = cur - temp * math.log(rng.random() + 1e-300)
        c = S.eval_from(seq, lo, int(thr) + 1)
        if c <= thr:
            S.set(seq, lo)
            cur = S.M
            if cur < best:
                best = cur
                bseq = S.seq[:]
                last_imp = _time.time()
    return best, bseq


def _pairwise(T, n):
    """d[i][j]: least start offset of j after i when j follows i (None if they do not conflict)."""
    D = [[None] * n for _ in range(n)]
    by_key = []
    for i in range(n):
        m = {}
        for k, p, w in T[i]:
            m.setdefault(k, []).append((p, w))
        by_key.append(m)
    for i in range(n):
        mi = by_key[i]
        for j in range(n):
            if i == j:
                continue
            b = None
            for k, lj in by_key[j].items():
                li = mi.get(k)
                if li is None:
                    continue
                for p, w in li:
                    for p2, w2 in lj:
                        if w or w2:
                            v = p - p2 + 1
                            if b is None or v > b:
                                b = v
            D[i][j] = b
    return D


def _kahn(S, pref):
    Sset = set(S)
    indeg = {i: 0 for i in S}
    for i in S:
        for j in pref[i]:
            if j in Sset:
                indeg[j] += 1
    rem = set(S)
    out = []
    while rem:
        z = sorted(i for i in rem if indeg[i] == 0)
        if not z:
            z = [min(rem, key=lambda i: (indeg[i], i))]
        for i in z:
            rem.discard(i)
            out.append(i)
            for j in pref[i]:
                if j in rem:
                    indeg[j] -= 1
    return out


def _layer_sa(T, lens, K, pref, h, deadline, rng, t0=1.5, t1=0.05, target=0):
    """Annealing over phase labels: each transaction gets a phase in 0..h-1; the order is the phases in turn,
    each phase ordered so that a transaction precedes those it prefers to precede (pairwise offsets)."""
    n = len(T)
    lab = [rng.randrange(h) for _ in range(n)]
    groups = [_kahn([i for i in range(n) if lab[i] == l], pref) for l in range(h)]
    seq = [x for g in groups for x in g]
    S = _Seq(T, lens, K, seq)
    cur = S.M
    best = cur
    bseq = seq[:]
    start = _time.time()
    span = max(1e-3, deadline - start)
    temp = t0
    it = 0
    while True:
        if (it & 63) == 0:
            now = _time.time()
            if now >= deadline or best <= target:
                break
            temp = t0 * (t1 / t0) ** min(1.0, (now - start) / span)
        it += 1
        i = rng.randrange(n)
        old = lab[i]
        new = rng.randrange(h)
        if new == old:
            continue
        go = [x for x in groups[old] if x != i]
        gn = _kahn(groups[new] + [i], pref)
        ng = groups[:]
        ng[old] = go
        ng[new] = gn
        lo = 0
        for l in range(min(old, new)):
            lo += len(groups[l])
        q = [x for g in ng for x in g]
        thr = cur - temp * math.log(rng.random() + 1e-300)
        c = S.eval_from(q, lo, int(thr) + 1)
        if c <= thr:
            S.set(q, lo)
            cur = S.M
            groups = ng
            lab[i] = new
            if cur < best:
                best = cur
                bseq = q[:]
    return best, bseq


def _lower_bound(T, lens, K):
    """Per-key bound: transactions whose last operation on a key is a write occupy disjoint spans of that key
    (each later one starts after the earlier one's last write), so the makespan is at least the least head plus
    the sum of the spans plus the least tail, over any group of them with heads/tails above thresholds."""
    lb = max(lens) if lens else 0
    spans = {}
    for t, ops in enumerate(T):
        first = {}
        last = {}
        for k, p, w in ops:
            if k not in first or p < first[k][0]:
                first[k] = (p, w)
            if k not in last or p > last[k][0]:
                last[k] = (p, w)
        for k, (p, w) in last.items():
            if w:
                f = first[k][0]
                spans.setdefault(k, []).append((f, p - f + 1, lens[t] - 1 - p))
    for k, lst in spans.items():
        heads = sorted(set(x[0] for x in lst))
        tails = sorted(set(x[2] for x in lst))
        for hd in heads:
            for tl in tails:
                tot = 0
                for f, sp, q in lst:
                    if f >= hd and q >= tl:
                        tot += sp
                if tot and hd + tot + tl > lb:
                    lb = hd + tot + tl
    return lb


def get_best_schedule(workload, num_seqs):
    """Search for a low-makespan order: annealing over orders, plus annealing over phase labels when the
    conflict graph is sparse; time-budgeted (the whole program stays well inside the 600 s limit)."""
    t_start = _time.time()
    k = _CALLS[0]
    _CALLS[0] += 1
    remaining = _T_IMPORT + _TOTAL_BUDGET - t_start
    budget = max(1.0, remaining * _SHARES[min(k, len(_SHARES) - 1)])
    deadline = t_start + budget
    rng = random.Random()
    T, lens, K = _prep(workload)
    n = len(T)
    if n <= 1:
        seq = list(range(n))
        return (workload.get_opt_seq_cost(seq) if n else 0), seq
    lb = _lower_bound(T, lens, K)
    D = _pairwise(T, n)
    pairs = n * (n - 1)
    conf = sum(1 for i in range(n) for j in range(n) if i != j and D[i][j] is not None)
    density = conf / pairs
    best = None
    bseq = None
    if density < 0.6:
        pref = [set(j for j in range(n) if j != i and D[i][j] is not None and D[j][i] is not None
                    and D[i][j] < D[j][i]) for i in range(n)]
        # phase-label annealing, several restarts, then order annealing from the best
        n_rest = 3
        lay_end = t_start + budget * 0.8
        for r in range(n_rest):
            now = _time.time()
            seg_end = now + (lay_end - now) / (n_rest - r)
            c, s = _layer_sa(T, lens, K, pref, 3, seg_end, rng, target=lb)
            if best is None or c < best:
                best, bseq = c, s
            if best <= lb:
                break
        c, s = _order_sa(T, lens, K, bseq, deadline, rng, 0.6, 0.05, target=lb)
        if c < best:
            best, bseq = c, s
    else:
        init = list(range(n))
        rng.shuffle(init)
        best, bseq = _order_sa(T, lens, K, init, deadline, rng, 1.0, 0.1, target=lb)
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
