import random

from txn_simulator import Workload
from workloads import WORKLOAD_1, WORKLOAD_2, WORKLOAD_3

# EVOLVE-BLOCK-START

import time as _time
import numpy as _np

_T0 = _time.time()          # module import time: start of the whole evaluation
_TOTAL = 540.0              # seconds for all calls together (the task limit is 600 s)
_CALLS = [0]
_NEG = -10 ** 6


def _lag_matrix(workload):
    """A[i, j]: minimum start(j) - start(i) when i precedes j (NEG if they do not conflict).

    The simulator places each transaction as early as all locks of earlier transactions allow, so a
    schedule's makespan is the longest path in the DAG of these pairwise lags (start 1, plus length - 1)."""
    n = workload.num_txns
    kid = {}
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


def _heads_tails(q, A, Lm1):
    """Earliest starts (heads) and longest path from each node to the end (tails, incl. its length - 1)."""
    n = len(q)
    AQ = A[_np.ix_(q, q)]
    h = _np.empty(n, dtype=_np.int64)
    tl = _np.empty(n, dtype=_np.int64)
    h[0] = 1
    for t in range(1, n):
        v = (h[:t] + AQ[:t, t]).max()
        h[t] = v if v > 1 else 1
    Lq = Lm1[q]
    tl[n - 1] = Lq[n - 1]
    for t in range(n - 2, -1, -1):
        v = (AQ[t, t + 1:] + tl[t + 1:]).max()
        tl[t] = v if v > Lq[t] else Lq[t]
    return h, tl


def _reloc_profile(q, xp, A, Lm1):
    """Exact makespan of moving q[xp] to every position p of the rest: max(Mm, through[p])."""
    x = q[xp]
    r = _np.delete(q, xp)
    h, tl = _heads_tails(r, A, Lm1)
    Mm = int((h + tl).max())
    H = _np.empty(len(r) + 1, dtype=_np.int64)
    H[0] = 1
    H[1:] = _np.maximum(_np.maximum.accumulate(h + A[r, x]), 1)
    T = _np.empty(len(r) + 1, dtype=_np.int64)
    T[-1] = Lm1[x]
    T[:-1] = _np.maximum(_np.maximum.accumulate((A[x, r] + tl)[::-1])[::-1], Lm1[x])
    return Mm, H + T, r


def get_best_schedule(workload, num_seqs):
    """Iterated local search over relocations, each move evaluated exactly at all positions at once.

    Returns:
        Tuple of (lowest makespan, corresponding schedule)
    """
    import random as _random
    start = _time.time()
    _CALLS[0] += 1
    remaining = _T0 + _TOTAL - start
    cap = remaining * (0.6 if _CALLS[0] == 1 else (0.5 if _CALLS[0] == 2 else 0.95))
    end = start + max(cap, 1.0)
    rng = _random.Random()
    n = workload.num_txns
    if n <= 1:
        seq = list(range(n))
        return (workload.get_opt_seq_cost(seq) if n else 0), seq
    A, L = _lag_matrix(workload)
    Lm1 = L - 1
    q = _np.array(rng.sample(range(n), n))
    h, tl = _heads_tails(q, A, Lm1)
    M = int((h + tl).max())
    best_M, best_q = M, q.copy()
    t_imp = start
    it = 0
    last_imp_it = 0
    while True:
        it += 1
        if (it & 15) == 0:
            now = _time.time()
            if now > end or now - t_imp > max(30.0, 1.5 * (t_imp - start)):
                break
        if rng.random() < 0.7:
            h, tl = _heads_tails(q, A, Lm1)
            crit = _np.nonzero(h + tl == M)[0]
            xp = int(crit[rng.randrange(len(crit))])
        else:
            xp = rng.randrange(n)
        Mm, thr, r = _reloc_profile(q, xp, A, Lm1)
        val = _np.maximum(Mm, thr)
        mv = val.min()
        ok = _np.nonzero(val == mv)[0]
        tt = thr[ok]
        ok = ok[tt == tt.min()]
        p = int(ok[rng.randrange(len(ok))])
        q = _np.insert(r, p, q[xp])
        M = int(val[p])
        if M < best_M:
            best_M, best_q = M, q.copy()
            t_imp = _time.time()
            last_imp_it = it
        elif it - last_imp_it > 2000:
            # kick: a few random relocations of the best order
            q = best_q.copy()
            for _ in range(rng.randint(2, 6)):
                i = rng.randrange(n)
                j = rng.randrange(n)
                v = q[i]
                q = _np.insert(_np.delete(q, i), j, v)
            h, tl = _heads_tails(q, A, Lm1)
            M = int((h + tl).max())
            last_imp_it = it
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
