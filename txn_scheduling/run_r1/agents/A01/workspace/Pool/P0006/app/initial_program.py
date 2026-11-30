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
