import random

from txn_simulator import Workload
from workloads import WORKLOAD_1, WORKLOAD_2, WORKLOAD_3

# EVOLVE-BLOCK-START

import math
import time
import numpy as np

_T_START = time.time()
_GLOBAL_LIMIT = 540.0      # seconds for the whole program (the task's limit is 600)
_SEC_PER_OP = 0.27         # budget per non-idle operation of a workload
_WALKERS = 32              # independent iterated-greedy walkers, evaluated together with numpy
_NEG = -10 ** 6


def _delay_matrix(workload):
    """D[u, v] = smallest start offset of v after u when u precedes v (max over conflicting op pairs of
    pos_u - pos_v + 1), _NEG if u and v do not conflict. get_opt_seq_cost(seq) is the longest path of this DAG
    (every start >= 1, makespan = max(start + len - 1))."""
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
    return D, L


def _lower_bound(workload):
    """Longest txn, and per key k the spans of the txns that write k: such a span runs from the txn's first op on
    k to its last write on k, and spans of two writers of k cannot overlap. lb = min head + sum of spans + min tail."""
    lb = max([t[0][3] for t in workload.txns if t] + [1])
    per = {}
    for t in workload.txns:
        if not t:
            continue
        L = t[0][3]
        byk = {}
        for (o, k, p, _) in t:
            e = byk.setdefault(k, [p, -1])
            e[0] = min(e[0], p)
            if o == "w":
                e[1] = max(e[1], p)
        for k, (p0, pw) in byk.items():
            if pw < 0:
                continue
            e = per.setdefault(k, [0, 10 ** 9, 10 ** 9])
            e[0] += pw - p0 + 1
            e[1] = min(e[1], p0 - 1)
            e[2] = min(e[2], L - pw)
    for span, head, tail in per.values():
        lb = max(lb, head + span + tail)
    return lb


def _gather(D, S):
    """Dp[r, u, v] = D[S[r, u], S[r, v]] for every row r (flat indexing is about twice as fast as 2-d fancy indexing)."""
    n = D.shape[0]
    return D.ravel()[S[:, :, None] * n + S[:, None, :]]


def _heads(Dp):
    """Start times of R sequences at once, from their gathered delay matrices Dp (R, m, m)."""
    R, m = Dp.shape[0], Dp.shape[1]
    DT = Dp.transpose(0, 2, 1).copy()      # DT[r, v, u] = Dp[r, u, v]: contiguous rows for the recurrence
    s = np.ones((R, m), dtype=np.int64)
    buf = np.empty((R, m), dtype=np.int64)
    for i in range(1, m):
        b = buf[:, :i]
        np.add(s[:, :i], DT[:, i, :i], out=b)
        v = b.max(1)
        np.maximum(v, 1, out=s[:, i])
    return s


def _tails(Dp, Ls):
    """Longest path from each txn's start to the end (including its own length - 1)."""
    R, m = Ls.shape
    q = Ls - 1
    buf = np.empty((R, m), dtype=np.int64)
    for i in range(m - 2, -1, -1):
        b = buf[:, :m - i - 1]
        np.add(Dp[:, i, i + 1:], q[:, i + 1:], out=b)
        v = b.max(1)
        np.maximum(v, q[:, i], out=q[:, i])
    return q


def _insert_all(D, L, S, X):
    """For each row r, the exact makespan of inserting X[r] into S[r] at every position 0..m, and the length of the
    longest path through X[r] (tie-break). Paths avoiding X[r] keep their length; the longest path through X[r]
    at position p is max over earlier u of (start_u + D[u, x]) plus max over later v of (D[x, v] + tail_v)."""
    R, m = S.shape
    if m == 0:
        v = L[X][:, None]
        return v, v
    Dp = _gather(D, S)
    s = _heads(Dp)
    q = _tails(Dp, L[S])
    m0 = (s + q).max(1)
    a = s + D[S, X[:, None]]
    b = D[X[:, None], S] + q
    h = np.empty((R, m + 1), dtype=np.int64)
    h[:, 0] = 1
    h[:, 1:] = np.maximum(np.maximum.accumulate(a, axis=1), 1)
    lx = (L[X] - 1)[:, None]
    tl = np.empty((R, m + 1), dtype=np.int64)
    tl[:, m] = lx[:, 0]
    tl[:, :m] = np.maximum(np.maximum.accumulate(b[:, ::-1], axis=1)[:, ::-1], lx)
    thr = h + tl
    return np.maximum(m0[:, None], thr), thr


def _insert_rows(rest, X, p):
    R, m = rest.shape
    idx = np.arange(m + 1)[None, :]
    src = np.minimum(idx - (idx > p[:, None]), max(m - 1, 0))
    new = np.take_along_axis(rest, src, axis=1) if m else np.zeros((R, 1), dtype=np.int64)
    new[np.arange(R), p] = X
    return new


def _choose(vals, thr, nrng):
    """Best position per row: smallest makespan, then shortest path through the txn, then at random."""
    key = (vals * 4096 + thr).astype(np.float64) + nrng.random(vals.shape)
    return key.argmin(1)


def _makespans(D, L, S):
    s = _heads(_gather(D, S))
    return (s + L[S] - 1).max(1)


def _construct(D, L, R, n, nrng):
    """NEH-style: insert the txns of a random order one by one at their best position (R orders at once)."""
    orders = np.array([nrng.permutation(n) for _ in range(R)], dtype=np.int64)
    S = orders[:, :1]
    for j in range(1, n):
        X = orders[:, j]
        vals, thr = _insert_all(D, L, S, X)
        S = _insert_rows(S, X, _choose(vals, thr, nrng))
    return S, _makespans(D, L, S)


def _multi_ig(D, L, R, deadline, nrng, lb, temp=0.35):
    """R independent iterated-greedy walkers: each removes the same number k of random txns, reinserts them one by
    one at their best position, and accepts with an annealing rule. In the last 30% of the time, every 100
    iterations the worst quarter of the walkers restarts from copies of the best quarter."""
    n = D.shape[0]
    t0 = time.time()
    cur, cc = _construct(D, L, R, n, nrng)
    best = int(cc.min())
    bseq = cur[int(cc.argmin())].copy()
    kmin, kmax = max(2, n // 25), max(4, n // 10)
    kmax = min(kmax, n - 1)
    kmin = min(kmin, kmax)
    ar = np.arange(R)
    it = 0
    span = max(1e-6, deadline - t0)
    while best > lb and time.time() < deadline:
        it += 1
        k = int(nrng.integers(kmin, kmax + 1))
        rempos = np.argsort(nrng.random((R, n)), axis=1)[:, :k]
        mask = np.zeros((R, n), dtype=bool)
        mask[ar[:, None], rempos] = True
        out = cur[mask].reshape(R, k)
        out = np.take_along_axis(out, np.argsort(nrng.random((R, k)), axis=1), axis=1)
        rest = cur[~mask].reshape(R, n - k)
        for j in range(k):
            vals, thr = _insert_all(D, L, rest, out[:, j])
            p = _choose(vals, thr, nrng)
            c = vals[ar, p]
            rest = _insert_rows(rest, out[:, j], p)
        acc = (c <= cc) | (nrng.random(R) < np.exp(np.minimum(0, cc - c) / temp))
        cur[acc] = rest[acc]
        cc[acc] = c[acc]
        if cc.min() < best:
            best = int(cc.min())
            bseq = cur[int(cc.argmin())].copy()
        if it % 100 == 0 and R >= 4 and (time.time() - t0) > 0.7 * span:
            order = np.argsort(cc + nrng.random(R) * 0.5)
            nrep = R // 4
            cur[order[-nrep:]] = cur[order[:nrep]]
            cc[order[-nrep:]] = cc[order[:nrep]]
    return best, [int(x) for x in bseq]


def get_best_schedule(workload, num_seqs):
    t0 = time.time()
    n = workload.num_txns
    if n <= 2:
        cands = [list(range(n)), list(range(n))[::-1]]
        seq = min(cands, key=workload.get_opt_seq_cost)
        return (workload.get_opt_seq_cost(seq) if n else 0), seq
    nrng = np.random.default_rng(random.randrange(2 ** 63))
    D, L = _delay_matrix(workload)
    lb = _lower_bound(workload)
    n_ops = sum(len(t) for t in workload.txns)
    budget = min(_SEC_PER_OP * n_ops, _T_START + _GLOBAL_LIMIT - t0)
    deadline = t0 + max(budget, 1.0)
    best, seq = _multi_ig(D, L, _WALKERS, deadline, nrng, lb)
    assert sorted(seq) == list(range(n))
    return workload.get_opt_seq_cost(seq), seq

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
