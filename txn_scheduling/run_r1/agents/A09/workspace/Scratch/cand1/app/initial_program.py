import random

from txn_simulator import Workload
from workloads import WORKLOAD_1, WORKLOAD_2, WORKLOAD_3

# EVOLVE-BLOCK-START

import math
import time
import numpy as np

_T_START = [None]
_TOTAL_BUDGET = 520.0          # seconds for all calls together (the task's limit is 600)
_SHARES = (0.62, 0.12, 0.26)   # budget shares of the 1st, 2nd and 3rd call (unused time rolls over)
_CALLS = [0]


class _Fast:
    """Exact re-implementation of Workload.get_opt_seq_cost with per-key state.

    For every key k keep LA[k] (latest time any op touched k) and LW[k] (latest write time). An op of a txn
    starting at s runs at time s+pos-1; a write must come after LA[k], a read after LW[k]."""

    def __init__(self, w):
        keys = {}
        self.n = w.num_txns
        self.ops = []
        for t in w.txns:
            lst = []
            for (o, k, p, L) in t:
                if k not in keys:
                    keys[k] = len(keys)
                lst.append((keys[k], p, o == 'w'))
            self.ops.append(lst)
        self.nk = max(1, len(keys))
        self.L = [t[0][3] if t else 0 for t in w.txns]
        self.pops = [tuple((k, 2 - p, iw, p - 1) for (k, p, iw) in lst) for lst in self.ops]
        self.Ln = np.array(self.L, np.int64)

    def cost(self, seq):
        LA = [-10 ** 6] * self.nk
        LW = [-10 ** 6] * self.nk
        pops = self.pops
        L = self.L
        mk = 0
        for j in seq:
            ops = pops[j]
            s = 1
            for (k, c, iw, d) in ops:
                v = (LA[k] if iw else LW[k]) + c
                if v > s:
                    s = v
            for (k, c, iw, d) in ops:
                t = s + d
                if t > LA[k]:
                    LA[k] = t
                if iw and t > LW[k]:
                    LW[k] = t
            e = s + L[j] - 1
            if e > mk:
                mk = e
        return mk

    def lower_bound(self):
        """Valid lower bound: the longest txn, and per key k the spans of the txns that write k. For such a txn the
        span runs from its first op on k to its last write on k; spans of two writers of k cannot overlap (a later
        writer's reads follow the earlier one's last write, its writes follow all of the earlier one's ops)."""
        lb = max(self.L) if self.L else 0
        per = {}
        for i, lst in enumerate(self.ops):
            byk = {}
            for (k, p, iw) in lst:
                a = byk.setdefault(k, [p, -1])
                a[0] = min(a[0], p)
                if iw:
                    a[1] = max(a[1], p)
            for k, (p0, pw) in byk.items():
                if pw < 0:
                    continue
                e = per.setdefault(k, [0, 10 ** 9, 10 ** 9])
                e[0] += pw - p0 + 1
                e[1] = min(e[1], p0 - 1)
                e[2] = min(e[2], self.L[i] - pw)
        for k, (span, head, tail) in per.items():
            lb = max(lb, head + span + tail)
        return lb


class _Batch:
    """Evaluates the insertion of one txn at every position of a sequence at once (numpy)."""
    NEG = -10 ** 6

    def __init__(self, f):
        self.f = f
        self.req = []
        self.upd = []
        for lst in f.ops:
            ks = np.array([k for k, p, iw in lst], np.int64)
            c = np.array([2 - p for k, p, iw in lst], np.int64)
            iwa = np.array([iw for k, p, iw in lst], bool)
            dA = {}
            dW = {}
            for k, p, w_ in lst:
                dA[k] = max(dA.get(k, -1), p - 1)
                if w_:
                    dW[k] = max(dW.get(k, -1), p - 1)
            uk = np.array(sorted(dA), np.int64)
            da = np.array([dA[k] for k in sorted(dA)], np.int64)
            wk = np.array(sorted(dW), np.int64)
            dw = np.array([dW[k] for k in sorted(dW)], np.int64)
            self.req.append((ks, c, iwa))
            self.upd.append((uk, da, wk, dw))
        self.L = f.Ln

    def apply(self, LA, LW, j):
        ks, c, iwa = self.req[j]
        if len(ks) == 0:
            return np.ones(LA.shape[0], np.int64)
        s = (np.where(iwa, LA[:, ks], LW[:, ks]) + c).max(1)
        np.maximum(s, 1, out=s)
        uk, da, wk, dw = self.upd[j]
        LA[:, uk] = np.maximum(LA[:, uk], s[:, None] + da)
        if len(wk):
            LW[:, wk] = np.maximum(LW[:, wk], s[:, None] + dw)
        return s

    def insert_scan(self, seq, x):
        m = len(seq)
        nk = self.f.nk
        LA = np.full((m + 1, nk), self.NEG, np.int64)
        LW = LA.copy()
        MK = np.zeros(m + 1, np.int64)
        la = LA[0:1].copy()
        lw = LW[0:1].copy()
        mk = 0
        L = self.L
        for t, j in enumerate(seq):
            s = self.apply(la, lw, j)
            mk = max(mk, int(s[0]) + int(L[j]) - 1)
            LA[t + 1] = la[0]
            LW[t + 1] = lw[0]
            MK[t + 1] = mk
        s = self.apply(LA, LW, x)
        mk = np.maximum(MK, s + L[x] - 1)
        for t, j in enumerate(seq):
            R = t + 1
            s = self.apply(LA[:R], LW[:R], j)
            np.maximum(mk[:R], s + L[j] - 1, out=mk[:R])
        return mk


def _iterated_greedy(f, b, seq, deadline, rng, lb, d=4, T=0.5):
    """Remove d random txns, reinsert each at its best position (ties at random), accept like annealing."""
    cur = list(seq)
    cc = f.cost(cur)
    best, bc = cur[:], cc
    while time.time() < deadline and bc > lb:
        s = cur[:]
        rem = rng.sample(s, min(d, len(s) - 1))
        for x in rem:
            s.remove(x)
        c = cc
        for x in rem:
            mk = b.insert_scan(s, x)
            c = int(mk.min())
            pos = np.flatnonzero(mk == c)
            s.insert(int(pos[rng.randrange(len(pos))]), x)
        if c <= cc or rng.random() < math.exp(-(c - cc) / T):
            cur, cc = s, c
            if c < bc:
                best, bc = s[:], c
    return bc, best


def _anneal(f, seq, deadline, rng, lb, T0=3.0, T1=0.05):
    """Simulated annealing over orders: relocate, swap and block moves, full exact evaluation."""
    n = len(seq)
    cur = list(seq)
    cc = f.cost(cur)
    best, bc = cur[:], cc
    t0 = time.time()
    span = max(1e-6, deadline - t0)
    it = 0
    T = T0
    while bc > lb:
        if it & 255 == 0:
            now = time.time()
            if now >= deadline:
                break
            T = T0 * (T1 / T0) ** ((now - t0) / span)
        it += 1
        s = cur[:]
        i = rng.randrange(n)
        j = rng.randrange(n)
        r = rng.random()
        if r < 0.5:
            s.insert(j, s.pop(i))
        elif r < 0.8:
            s[i], s[j] = s[j], s[i]
        else:
            a = min(i, j)
            ln = rng.randint(2, 6)
            blk = s[a:a + ln]
            del s[a:a + ln]
            k = rng.randrange(len(s) + 1)
            s[k:k] = blk
        c = f.cost(s)
        if c <= cc or rng.random() < math.exp(-(c - cc) / T):
            cur, cc = s, c
            if c < bc:
                best, bc = s[:], c
    return bc, best


def get_best_schedule(workload, num_seqs):
    """Adaptive portfolio: probe iterated greedy and annealing briefly, give the rest of the budget to the better
    one (restarting from the best order found), stop early at a proven lower bound."""
    now = time.time()
    if _T_START[0] is None:
        _T_START[0] = now
    call = _CALLS[0]
    _CALLS[0] += 1
    used = now - _T_START[0]
    share = sum(_SHARES[:call + 1]) if call < len(_SHARES) else 1.0
    deadline = _T_START[0] + min(_TOTAL_BUDGET, _TOTAL_BUDGET * share)
    deadline = max(deadline, now + 5.0)
    deadline = min(deadline, _T_START[0] + _TOTAL_BUDGET + 20.0)
    rng = random.Random()
    n = workload.num_txns
    f = _Fast(workload)
    lb = f.lower_bound()
    b = _Batch(f)
    seq = list(range(n))
    rng.shuffle(seq)
    budget = deadline - time.time()
    probe = 0.08 * budget
    c_ig, s_ig = _iterated_greedy(f, b, seq, time.time() + probe, rng, lb)
    c_sa, s_sa = _anneal(f, seq, time.time() + probe, rng, lb)
    if c_ig <= c_sa:
        c, s = _iterated_greedy(f, b, s_ig, deadline, rng, lb)
    else:
        c, s = _anneal(f, s_sa, deadline, rng, lb, T0=1.5)
    best_c, best_s = min((c_ig, s_ig), (c_sa, s_sa), (c, s), key=lambda z: z[0])
    assert sorted(best_s) == list(range(n))
    return workload.get_opt_seq_cost(best_s), best_s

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
