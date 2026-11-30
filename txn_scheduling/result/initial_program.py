import random

from txn_simulator import Workload
from workloads import WORKLOAD_1, WORKLOAD_2, WORKLOAD_3

# EVOLVE-BLOCK-START

import math as _math
import random as _random
import time as _time
import numpy as _np

_T0 = _time.time()          # module import time: start of the whole evaluation
_TOTAL = 545.0              # seconds for all calls together (the task limit is 600 s)
_CALLS = [0]
_NEG = -10 ** 6


def _lag_matrix(workload):
    """A[i, j]: minimum start(j) - start(i) when i precedes j (NEG if they do not conflict).

    The simulator starts each transaction as early as the locks of all earlier transactions allow, so the
    makespan of an order is the longest path in the DAG of these pairwise lags (from start 1, plus length - 1)."""
    n = workload.num_txns
    per_key = {}
    L = _np.zeros(n, dtype=_np.int64)
    for i, txn in enumerate(workload.txns):
        L[i] = txn[0][3] if txn else 0
        for (op, key, pos, _ln) in txn:
            per_key.setdefault(key, []).append((i, op == "w", pos - 1))
    A = _np.full((n, n), _NEG, dtype=_np.int64)
    for acc in per_key.values():
        if len(acc) < 2:
            continue
        ti = _np.array([a[0] for a in acc])
        tw = _np.array([a[1] for a in acc])
        to = _np.array([a[2] for a in acc])
        conf = (tw[:, None] | tw[None, :]) & (ti[:, None] != ti[None, :])
        val = _np.where(conf, to[:, None] - to[None, :] + 1, _NEG)
        _np.maximum.at(A, (_np.repeat(ti, len(ti)), _np.tile(ti, len(ti))), val.ravel())
    _np.fill_diagonal(A, _NEG)
    return A, L


def _heads(AQ, h, t0):
    """Earliest starts h[t] for t >= t0 (h[:t0] given)."""
    for t in range(max(t0, 0), len(h)):
        if t == 0:
            h[0] = 1
            continue
        v = (h[:t] + AQ[:t, t]).max()
        h[t] = v if v > 1 else 1


def _tails(AQ, tl, Lq, t1):
    """Longest path from node t to the end (incl. its length - 1), for t <= t1 (tl[t1+1:] given)."""
    n = len(tl)
    for t in range(min(t1, n - 1), -1, -1):
        if t == n - 1:
            tl[t] = Lq[t]
            continue
        v = (AQ[t, t + 1:] + tl[t + 1:]).max()
        tl[t] = v if v > Lq[t] else Lq[t]


def _heads_tails(q, A, Lm1):
    AQ = A[_np.ix_(q, q)]
    h = _np.empty(len(q), dtype=_np.int64)
    tl = _np.empty(len(q), dtype=_np.int64)
    _heads(AQ, h, 0)
    _tails(AQ, tl, Lm1[q], len(q) - 1)
    return h, tl


def _clique_bound(A, L):
    """A simple lower bound: for each pair of conflicting transactions the order costs at least
    min(lag(i,j), lag(j,i)); a set of transactions writing the same key is pairwise conflicting."""
    n = len(L)
    m = _np.minimum(A, A.T)
    lb = int(L.max()) if n else 0
    # greedy cliques: transactions whose pairwise min-lag is >= d, for each d
    for d in range(1, int(m.max()) + 1 if n > 1 else 1):
        G = m >= d
        deg = G.sum(1)
        order = _np.argsort(-deg)
        for s in order[: min(n, 20)]:
            cl = [int(s)]
            for v in order:
                v = int(v)
                if v != s and all(G[v, u] for u in cl):
                    cl.append(v)
            if len(cl) > 1:
                lb = max(lb, 1 + (len(cl) - 1) * d + int(L[cl].min()) - 1)
    return lb


def get_best_schedule(workload, num_seqs):
    """Large neighbourhood search: remove 3..10 transactions (a segment, critical ones or random ones) and
    reinsert them one by one, each at its exactly best position (all positions evaluated at once with
    head/tail longest paths); accept with a small annealing temperature.

    Returns:
        Tuple of (lowest makespan, corresponding schedule)
    """
    start = _time.time()
    _CALLS[0] += 1
    remaining = _T0 + _TOTAL - start
    cap = remaining * (0.62 if _CALLS[0] == 1 else (0.5 if _CALLS[0] == 2 else 0.97))
    end = start + max(cap, 1.0)
    rng = _random.Random()
    n = workload.num_txns
    if n <= 2:
        seq = list(range(n))
        return (workload.get_opt_seq_cost(seq) if n else 0), seq
    A, L = _lag_matrix(workload)
    Lm1 = L - 1
    lb = _clique_bound(A, L)
    q = _np.array(rng.sample(range(n), n))
    h, tl = _heads_tails(q, A, Lm1)
    M = int((h + tl).max())
    best_M, best_q = M, q.copy()
    temp = 0.3
    kmax = min(10, n - 1)
    kmin = min(3, kmax)
    while best_M > lb and _time.time() < end:
        k = rng.randint(kmin, kmax)
        mode = rng.random()
        if mode < 0.4:
            i = rng.randrange(n - k + 1)
            rem = list(range(i, i + k))
        elif mode < 0.7:
            crit = list(_np.nonzero(h + tl >= M - 1)[0])
            rng.shuffle(crit)
            rem = crit[:k]
        else:
            rem = rng.sample(range(n), k)
        xs = [int(q[i]) for i in rem]
        rng.shuffle(xs)
        r = _np.delete(q, rem)
        rh, rt = _heads_tails(r, A, Lm1)
        for x in xs:
            Mm = int((rh + rt).max())
            H = _np.empty(len(r) + 1, dtype=_np.int64)
            H[0] = 1
            H[1:] = _np.maximum(_np.maximum.accumulate(rh + A[r, x]), 1)
            T = _np.empty(len(r) + 1, dtype=_np.int64)
            T[-1] = Lm1[x]
            T[:-1] = _np.maximum(_np.maximum.accumulate((A[x, r] + rt)[::-1])[::-1], Lm1[x])
            thr = H + T
            val = _np.maximum(Mm, thr)
            ok = _np.nonzero(val == val.min())[0]
            tt = thr[ok]
            ok = ok[tt == tt.min()]
            p = int(ok[rng.randrange(len(ok))])
            r = _np.insert(r, p, x)
            # update heads from p and tails up to p
            AQ = A[_np.ix_(r, r)]
            rh = _np.insert(rh, p, 0)
            rt = _np.insert(rt, p, 0)
            _heads(AQ, rh, p)
            _tails(AQ, rt, Lm1[r], p)
        M2 = int((rh + rt).max())
        if M2 <= M or rng.random() < _math.exp(-(M2 - M) / temp):
            q, h, tl, M = r, rh, rt, M2
            if M < best_M:
                best_M, best_q = M, q.copy()
    seq = [int(v) for v in best_q]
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
