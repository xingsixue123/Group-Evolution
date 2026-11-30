import random

from txn_simulator import Workload
from workloads import WORKLOAD_1, WORKLOAD_2, WORKLOAD_3

# EVOLVE-BLOCK-START

import math
import time as _time
import numpy as np

_T_IMPORT = _time.time()
_TOTAL_BUDGET = 540.0          # seconds for all calls of this process (the task's limit is 600 s)
_CALLS = [0]
_SHARES = (0.68, 0.5, 1.0)     # share of the remaining budget for the 1st, 2nd, 3rd+ call
_NEGB = -(1 << 40)


def _prep(workload):
    """Transactions as tuples of (key id, 0-based position, is_write), and their lengths."""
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


def _lag_matrix(T, n):
    """D[u, v]: least start offset of v after u when u comes earlier in the order (max over conflicting op
    pairs of pos_u - pos_v + 1); _NEGB when they do not conflict. The makespan of an order is the longest path
    of the DAG these lags induce (start >= 0) plus the length of its last transaction."""
    D = np.full((n, n), _NEGB, dtype=np.int64)
    byk = {}
    for i, ops in enumerate(T):
        for k, p, w in ops:
            byk.setdefault(k, []).append((i, p, w))
    for lst in byk.values():
        for (u, pu, wu) in lst:
            for (v, pv, wv) in lst:
                if u != v and (wu or wv) and pu - pv + 1 > D[u, v]:
                    D[u, v] = pu - pv + 1
    return D


def _lower_bound(T, lens, K):
    """Per key: transactions whose last operation on the key is a write occupy disjoint spans of it (a later one
    starts after the earlier one's last write), so the makespan is at least the least head plus the sum of the
    spans plus the least tail, over any group of them with heads and tails above thresholds."""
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


class _State:
    """An order with its heads s (earliest starts) and tails t (longest path from a start to the end), plus the
    per-key states of every prefix (forward) and every suffix (backward), so that the heads and tails of the order
    without a block are recomputed only where they change."""

    def __init__(self, T, lens, K, seq):
        self.T, self.lens, self.K = T, lens, K
        n = len(seq)
        self.n = n
        self.seq = list(seq)
        self.FA = [None] * (n + 1)
        self.FW = [None] * (n + 1)
        self.s = [0] * n
        self.GA = [None] * (n + 1)
        self.GW = [None] * (n + 1)
        self.t = [0] * n
        self.GA[n] = [_NEGB] * K
        self.GW[n] = [_NEGB] * K
        self._fwd(0)
        self._bwd(n - 1)

    def _fwd(self, lo):
        T, seq = self.T, self.seq
        if lo == 0:
            A = [-1] * self.K
            Wt = [-1] * self.K
        else:
            A = self.FA[lo][:]
            Wt = self.FW[lo][:]
        FA, FW, S = self.FA, self.FW, self.s
        for i in range(lo, self.n):
            FA[i] = A[:]
            FW[i] = Wt[:]
            ops = T[seq[i]]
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
            S[i] = s
        FA[self.n] = A
        FW[self.n] = Wt

    def _bwd(self, hi):
        T, seq, lens = self.T, self.seq, self.lens
        RA = self.GA[hi + 1][:]
        RW = self.GW[hi + 1][:]
        GA, GW, Q = self.GA, self.GW, self.t
        for idx in range(hi, -1, -1):
            x = seq[idx]
            ops = T[x]
            q = lens[x]
            for k, p, w in ops:
                c = p + 1 + (RA[k] if w else RW[k])
                if c > q:
                    q = c
            for k, p, w in ops:
                v = q - p
                if v > RA[k]:
                    RA[k] = v
                if w and v > RW[k]:
                    RW[k] = v
            Q[idx] = q
            GA[idx] = RA[:]
            GW[idx] = RW[:]

    def removed(self, a, l):
        """Heads and tails of the order without seq[a:a+l]."""
        T, lens, seq = self.T, self.lens, self.seq
        s = self.s[:a]
        A = self.FA[a][:]
        Wt = self.FW[a][:]
        for i in range(a + l, self.n):
            ops = T[seq[i]]
            x0 = 0
            for k, p, w in ops:
                b = (A[k] if w else Wt[k]) + 1 - p
                if b > x0:
                    x0 = b
            for k, p, w in ops:
                x = x0 + p
                if x > A[k]:
                    A[k] = x
                if w and x > Wt[k]:
                    Wt[k] = x
            s.append(x0)
        tl = [0] * a
        RA = self.GA[a + l][:]
        RW = self.GW[a + l][:]
        for idx in range(a - 1, -1, -1):
            x = seq[idx]
            ops = T[x]
            q = lens[x]
            for k, p, w in ops:
                c = p + 1 + (RA[k] if w else RW[k])
                if c > q:
                    q = c
            for k, p, w in ops:
                v = q - p
                if v > RA[k]:
                    RA[k] = v
                if w and v > RW[k]:
                    RW[k] = v
            tl[idx] = q
        return s, tl + self.t[a + l:]

    def apply(self, newseq, lo, hi):
        """Replace the order by newseq, which differs from it only on positions lo..hi."""
        self.seq = newseq
        self._fwd(lo)
        self._bwd(hi)

    def makespan(self):
        return max(a + b for a, b in zip(self.s, self.t)) if self.n else 0


def _block_insert_all(D, lens_arr, R, s, t, B):
    """Exact makespan of inserting the block B (kept in its order) at every position 0..len(R) of the order R
    with heads s and tails t; also the longest path through the block (a tie-break)."""
    m = len(R)
    l = len(B)
    Ra = np.asarray(R, dtype=np.int64)
    Ba = np.asarray(B, dtype=np.int64)
    sa = np.asarray(s, dtype=np.int64)
    ta = np.asarray(t, dtype=np.int64)
    MR = int((sa + ta).max()) if m else 0
    H = np.full((m + 1, l), _NEGB, dtype=np.int64)
    Tm = np.full((l, m + 1), _NEGB, dtype=np.int64)
    if m:
        H[1:] = np.maximum.accumulate(D[np.ix_(Ra, Ba)] + sa[:, None], axis=0)
        Tm[:, :m] = np.maximum.accumulate((D[np.ix_(Ba, Ra)] + ta[None, :])[:, ::-1], axis=1)[:, ::-1]
    Dbb = D[np.ix_(Ba, Ba)]
    h = []
    for a in range(l):
        v = np.maximum(H[:, a], 0)
        for b in range(a):
            v = np.maximum(v, h[b] + Dbb[b, a])
        h.append(v)
    tt = [None] * l
    for a in range(l - 1, -1, -1):
        v = np.maximum(Tm[a], lens_arr[B[a]])
        for b in range(a + 1, l):
            v = np.maximum(v, tt[b] + Dbb[a, b])
        tt[a] = v
    thr = h[0] + tt[0]
    for a in range(1, l):
        thr = np.maximum(thr, h[a] + tt[a])
    return np.maximum(thr, MR), thr


def _block_sa(T, lens, K, D, init, deadline, rng, temp0, temp1, lmax, mean_l, target):
    """Annealing whose move takes a block of consecutive transactions out and puts it back at its best
    position among all positions (exact, via heads and tails); Metropolis acceptance on the makespan."""
    n = len(init)
    la = np.asarray(lens, dtype=np.int64)
    S = _State(T, lens, K, init)
    cur = S.makespan()
    best = cur
    bseq = S.seq[:]
    start = _time.time()
    span = max(1e-3, deadline - start)
    temp = temp0
    it = 0
    while best > target:
        if (it & 15) == 0:
            now = _time.time()
            if now >= deadline:
                break
            temp = temp0 * (temp1 / temp0) ** min(1.0, (now - start) / span)
        it += 1
        l = min(lmax, n - 1, 1 + int(rng.expovariate(1.0 / mean_l)))
        a = rng.randrange(n - l + 1)
        seq = S.seq
        B = seq[a:a + l]
        R = seq[:a] + seq[a + l:]
        s, t = S.removed(a, l)
        vals, thr = _block_insert_all(D, la, R, s, t, B)
        key = vals * 4096 + thr
        key[a] = 1 << 60
        mn = key.min()
        c = np.flatnonzero(key == mn)
        p = int(c[rng.randrange(len(c))])
        newc = int(vals[p])
        if newc <= cur or rng.random() < math.exp((cur - newc) / temp):
            ns = R[:p] + B + R[p:]
            S.apply(ns, min(a, p), max(a, p) + l - 1)
            cur = newc
            if cur < best:
                best = cur
                bseq = ns[:]
    return best, bseq


def _heads_tails(T, lens, K, seq):
    S = _State(T, lens, K, seq)
    return S.s, S.t


def _iterated_greedy(T, lens, K, D, init, deadline, rng, temp, target):
    """Remove 3-10 transactions (a segment, near-critical ones or random ones), reinsert each at its best
    position (exact; ties to the shortest path through it, then random); Metropolis acceptance."""
    n = len(init)
    la = np.asarray(lens, dtype=np.int64)
    seq = list(init)
    s, t = _heads_tails(T, lens, K, seq)
    cur = max(a + b for a, b in zip(s, t))
    best = cur
    bseq = seq[:]
    kmax = max(1, min(10, n - 1))
    kmin = min(3, kmax)
    while best > target and _time.time() < deadline:
        k = rng.randint(kmin, kmax)
        r = rng.random()
        if r < 0.4:
            a = rng.randrange(n - k + 1)
            idx = set(range(a, a + k))
        elif r < 0.7:
            s, t = _heads_tails(T, lens, K, seq)
            M = max(a + b for a, b in zip(s, t))
            crit = [i for i in range(n) if s[i] + t[i] >= M - 1]
            idx = set(rng.sample(crit, min(k, len(crit))))
        else:
            idx = set(rng.sample(range(n), k))
        R = [seq[i] for i in range(n) if i not in idx]
        out = [seq[i] for i in idx]
        rng.shuffle(out)
        c = cur
        for x in out:
            s, t = _heads_tails(T, lens, K, R)
            vals, thr = _block_insert_all(D, la, R, s, t, [x])
            key = vals * 4096 + thr
            mn = key.min()
            cc = np.flatnonzero(key == mn)
            p = int(cc[rng.randrange(len(cc))])
            R.insert(p, x)
            c = int(vals[p])
        if c <= cur or rng.random() < math.exp((cur - c) / temp):
            seq = R
            cur = c
            if c < best:
                best = c
                bseq = seq[:]
    return best, bseq


def get_best_schedule(workload, num_seqs):
    """Order the transactions by local search on an exact longest-path model of the cost: block-move annealing
    with all-position insertion when nearly all pairs conflict, iterated greedy otherwise. Time-budgeted."""
    t_start = _time.time()
    k = _CALLS[0]
    _CALLS[0] += 1
    remaining = _T_IMPORT + _TOTAL_BUDGET - t_start
    budget = max(1.0, remaining * _SHARES[min(k, len(_SHARES) - 1)])
    deadline = t_start + budget
    rng = random.Random()
    T, lens, K = _prep(workload)
    n = len(T)
    if n <= 2:
        best = None
        for seq in ([list(range(n))] + ([[1, 0]] if n == 2 else [])):
            c = workload.get_opt_seq_cost(seq) if n else 0
            if best is None or c < best[0]:
                best = (c, seq)
        return best
    lb = _lower_bound(T, lens, K)
    D = _lag_matrix(T, n)
    conf = int((D > _NEGB // 2).sum())
    density = conf / float(n * (n - 1))
    init = list(range(n))
    rng.shuffle(init)
    if density >= 0.6:
        best, bseq = _block_sa(T, lens, K, D, init, deadline, rng, 1.0, 0.1, 8, 2.0, lb)
    else:
        best, bseq = _iterated_greedy(T, lens, K, D, init, deadline, rng, 0.3, lb)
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
