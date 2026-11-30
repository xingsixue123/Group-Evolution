import math as _math
import random as _random
import time as _time
import numpy as _np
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


