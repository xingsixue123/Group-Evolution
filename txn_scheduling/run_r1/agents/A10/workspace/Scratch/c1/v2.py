import random

from txn_simulator import Workload
from workloads import WORKLOAD_1, WORKLOAD_2, WORKLOAD_3

# EVOLVE-BLOCK-START
import math
import time
import numpy as np

_T_FIRST = [None]
_TOTAL_BUDGET = 540.0

NEGI = -10**6

def dmatrix(workload):
    n = workload.num_txns
    ops = [[(o, k, p) for (o, k, p, _) in t] for t in workload.txns]
    L = np.array([t[0][3] if t else 1 for t in workload.txns], dtype=np.int64)
    D = np.full((n, n), NEGI, dtype=np.int64)
    bykey = {}
    for i in range(n):
        for (o, k, p) in ops[i]:
            bykey.setdefault(k, []).append((i, o, p))
    for k, lst in bykey.items():
        for (i, oi, pi) in lst:
            for (j, oj, pj) in lst:
                if i != j and (oi == 'w' or oj == 'w'):
                    v = pi - pj + 1
                    if v > D[i, j]: D[i, j] = v
    return D, L

def heads_tails(R, D, L):
    m = len(R)
    Ra = np.array(R, dtype=np.int64)
    Dsub = D[np.ix_(Ra, Ra)]
    s = np.ones(m, dtype=np.int64)
    for j in range(1, m):
        v = (s[:j] + Dsub[:j, j]).max()
        if v > 1: s[j] = v
    Lr = L[Ra] - 1
    q = Lr.copy()
    for i in range(m - 2, -1, -1):
        v = (Dsub[i, i + 1:] + q[i + 1:]).max()
        if v > q[i]: q[i] = v
    return s, q, Ra

def scan(t, s, q, Ra, D, L):
    """cost through t for every insertion position p=0..m (t before Ra[p])"""
    m = len(Ra)
    a = s + D[Ra, t]                      # head candidates
    H = np.empty(m + 1, dtype=np.int64); H[0] = 1
    if m: H[1:] = np.maximum.accumulate(np.maximum(a, 1))
    b = D[t, Ra] + q
    Tt = np.empty(m + 1, dtype=np.int64); Tt[m] = L[t] - 1
    if m: Tt[:m] = np.maximum(np.maximum.accumulate(b[::-1])[::-1], L[t] - 1)
    return H + Tt

def cost_of(R, D, L):
    s, q, Ra = heads_tails(R, D, L)
    return int((s + q).max()) if len(R) else 0

def evalfull(R, D, L):
    s, q, Ra = heads_tails(R, D, L)
    sq = s + q
    M = int(sq.max())
    return M, int((sq == M).sum()), int(sq.sum())

def reinsert(R, rem, D, L, rnd, mode):
    R = R[:]
    rem = rem[:]
    while rem:
        s, q, Ra = heads_tails(R, D, L)
        MR = int((s + q).max()) if len(R) else 0
        best = None
        for t in rem:
            c = np.maximum(scan(t, s, q, Ra, D, L), MR)
            c2 = c * 1000 + rnd_noise(len(c), rnd)
            o = np.argsort(c2, kind='stable')
            b0 = c[o[0]]
            reg = (c[o[1]] - b0) if len(o) > 1 else 0
            key = (-reg, b0) if mode == 'regret' else (b0,)
            if best is None or key < best[0]:
                best = (key, t, int(o[0]))
        _, t, p = best
        R.insert(p, t)
        rem.remove(t)
    return R

def rnd_noise(m, rnd):
    return np.array([rnd.random() * 999 for _ in range(m)])

def lns(seq, D, L, secs, rnd, kmin=3, kmax=12, lb=0):
    n = len(seq)
    cur = seq[:]; curv = evalfull(cur, D, L)
    best = cur[:]; bestv = curv
    t0 = time.time(); it = 0
    conf = [np.nonzero(D[i] > NEGI)[0] for i in range(n)]
    while time.time() - t0 < secs and bestv[0] > lb:
        it += 1
        k = rnd.randint(kmin, kmax)
        r = rnd.random()
        if r < 0.4:
            rem = rnd.sample(cur, k)
        elif r < 0.7:
            seed = rnd.randrange(n); pool = list(conf[seed])
            rem = [seed] + rnd.sample(pool, min(k - 1, len(pool)))
            rem = list(dict.fromkeys(rem))
        else:
            i = rnd.randrange(n - k + 1); rem = cur[i:i + k]
        R = [x for x in cur if x not in set(rem)]
        rnd.shuffle(rem)
        new = reinsert(R, rem, D, L, rnd, 'regret' if rnd.random() < 0.5 else 'greedy')
        v = evalfull(new, D, L)
        if v[:2] <= curv[:2]:
            cur, curv = new, v
            if v < bestv:
                best, bestv = new[:], v
    return bestv[0], best, it


def _compile_lengths(workload):
    return [(None, None, t[0][3] if t else 1) for t in workload.txns]


def lower_bound(workload, T):
    """Simple valid lower bound: longest transaction, and for each key the chain of its writers
    (pairwise conflicting, so their starts are separated by at least the smallest pairwise minimum offset)."""
    n = workload.num_txns
    lb = max(t[2] for t in T)
    writers = {}
    ops = []
    for i, t in enumerate(workload.txns):
        for (o, k, p, _) in t:
            if o == 'w':
                writers.setdefault(k, set()).add(i)
    pos = [[(o, k, p) for (o, k, p, _) in t] for t in workload.txns]
    def dmin(i, j):
        best = None
        for (oi, ki, pi) in pos[i]:
            for (oj, kj, pj) in pos[j]:
                if ki == kj and (oi == 'w' or oj == 'w'):
                    v = pi - pj + 1
                    if best is None or v > best:
                        best = v
        return best
    for k, S in writers.items():
        S = sorted(S)
        if len(S) < 2 or len(S) > 60:
            continue
        sep = None
        for a in range(len(S)):
            for b in range(a + 1, len(S)):
                v = min(dmin(S[a], S[b]), dmin(S[b], S[a]))
                if sep is None or v < sep:
                    sep = v
        sep = max(sep, 0)
        minL = min(T[i][2] for i in S)
        lb = max(lb, 1 + (len(S) - 1) * sep + minL - 1)
    return lb



def get_best_schedule(workload, num_seqs):
    now = time.time()
    if _T_FIRST[0] is None:
        _T_FIRST[0] = now
    n = workload.num_txns
    D, L = dmatrix(workload)
    T = _compile_lengths(workload)
    nops = sum(len(t) for t in workload.txns)
    remaining = _TOTAL_BUDGET - (now - _T_FIRST[0]) - 10.0
    budget = max(5.0, min(90.0 + 0.13 * nops, remaining))
    lb = lower_bound(workload, T)
    rnd = random.Random()
    order = list(range(n))
    rnd.shuffle(order)
    seq = reinsert([], order, D, L, rnd, 'greedy')
    best, bestseq, _ = lns(seq, D, L, now + budget - time.time(), rnd, lb=lb)
    assert sorted(bestseq) == list(range(n))
    return best, bestseq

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
