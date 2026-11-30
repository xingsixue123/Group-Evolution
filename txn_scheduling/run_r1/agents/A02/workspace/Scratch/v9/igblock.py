# EVOLVE-BLOCK-START

import math as _math
import random as _random
import time as _time
import numpy as _np

_T0 = _time.time()          # module import time: start of the whole evaluation
_TOTAL = 545.0              # seconds for all calls together (the task limit is 600 s)
_CALLS = [0]
_NEG = -10 ** 6
_TEMP = 0.3
_USE_LS = True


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


# ---- iterated greedy with insertion local search (prototype; uses _lag_matrix, _clique_bound of P0009) ----

class _Ord:
    """An order q with its lag submatrix AQ, heads h (earliest starts) and tails tl (longest path to the end,
    including the node's length - 1).  Makespan = max(h + tl)."""

    def __init__(self, A, Lm1, q):
        self.A, self.Lm1 = A, Lm1
        self.set(_np.asarray(q, dtype=_np.int64))

    def set(self, q):
        self.q = q
        self.AQ = self.A[_np.ix_(q, q)]
        n = len(q)
        self.h = _np.empty(n, dtype=_np.int64)
        self.tl = _np.empty(n, dtype=_np.int64)
        _heads(self.AQ, self.h, 0)
        _tails(self.AQ, self.tl, self.Lm1[q], n - 1)

    def M(self):
        return int((self.h + self.tl).max())

    def ncrit(self, M):
        return int((self.h + self.tl >= M).sum())

    def probe(self, x):
        """Makespan with x inserted at every position 0..n, and the path length through x."""
        r, rh, rt = self.q, self.h, self.tl
        n = len(r)
        Mm = int((rh + rt).max()) if n else 0
        H = _np.empty(n + 1, dtype=_np.int64)
        H[0] = 1
        H[1:] = _np.maximum(_np.maximum.accumulate(rh + self.A[r, x]), 1)
        T = _np.empty(n + 1, dtype=_np.int64)
        T[-1] = self.Lm1[x]
        T[:-1] = _np.maximum(_np.maximum.accumulate((self.A[x, r] + rt)[::-1])[::-1], self.Lm1[x])
        thr = H + T
        return _np.maximum(Mm, thr), thr

    def insert(self, x, p):
        q = _np.insert(self.q, p, x)
        AQ = _np.empty((len(q), len(q)), dtype=_np.int64)
        old = self.AQ
        idx = _np.arange(len(q)) != p
        AQ[_np.ix_(idx, idx)] = old
        AQ[p, :] = self.A[x, q]
        AQ[:, p] = self.A[q, x]
        self.q, self.AQ = q, AQ
        self.h = _np.insert(self.h, p, 0)
        self.tl = _np.insert(self.tl, p, 0)
        _heads(AQ, self.h, p)
        _tails(AQ, self.tl, self.Lm1[q], p)

    def remove(self, i):
        x = int(self.q[i])
        self.q = _np.delete(self.q, i)
        self.AQ = _np.delete(_np.delete(self.AQ, i, 0), i, 1)
        self.h = _np.delete(self.h, i)
        self.tl = _np.delete(self.tl, i)
        if len(self.q):
            _heads(self.AQ, self.h, i)
            _tails(self.AQ, self.tl, self.Lm1[self.q], i - 1)
        return x

    def copy(self):
        o = _Ord.__new__(_Ord)
        o.A, o.Lm1 = self.A, self.Lm1
        o.q, o.AQ, o.h, o.tl = self.q.copy(), self.AQ.copy(), self.h.copy(), self.tl.copy()
        return o


def _best_insert(o, x, rng):
    val, thr = o.probe(x)
    ok = _np.nonzero(val == val.min())[0]
    tt = thr[ok]
    ok = ok[tt == tt.min()]
    p = int(ok[rng.randrange(len(ok))])
    return p, int(val[p])


def _local_search(o, rng, end, max_pass=3):
    """Insertion local search: take each txn in random order, reinsert it at its best position; keep the move
    if (makespan, number of critical txns) does not get worse."""
    M = o.M()
    nc = o.ncrit(M)
    for _ in range(max_pass):
        improved = False
        for x in rng.sample(list(o.q), len(o.q)):
            if _time.time() > end:
                return
            i = int(_np.nonzero(o.q == x)[0][0])
            keep = o.copy()
            o.remove(i)
            p, _v = _best_insert(o, x, rng)
            o.insert(x, p)
            M2 = o.M()
            nc2 = o.ncrit(M2)
            if (M2, nc2) < (M, nc):
                M, nc = M2, nc2
                improved = True
            elif (M2, nc2) > (M, nc):
                o.__dict__.update(keep.__dict__)
        if not improved:
            return


def _igls(A, L, lb, end, rng, use_ls=True):
    n = len(L)
    Lm1 = L - 1
    o = _Ord(A, Lm1, rng.sample(range(n), n))
    if use_ls:
        _local_search(o, rng, end)
    M = o.M()
    best_M, best_q = M, o.q.copy()
    temp = _TEMP
    kmax = min(10, n - 1)
    kmin = min(3, kmax)
    while best_M > lb and _time.time() < end:
        k = rng.randint(kmin, kmax)
        mode = rng.random()
        if mode < 0.4:
            i = rng.randrange(n - k + 1)
            rem = list(range(i, i + k))
        elif mode < 0.7:
            crit = list(_np.nonzero(o.h + o.tl >= M - 1)[0])
            rng.shuffle(crit)
            rem = crit[:k]
        else:
            rem = rng.sample(range(n), k)
        o2 = o.copy()
        xs = [int(o2.q[i]) for i in rem]
        keep = _np.ones(n, dtype=bool)
        keep[rem] = False
        o2.set(o2.q[keep])
        rng.shuffle(xs)
        for x in xs:
            p, _v = _best_insert(o2, x, rng)
            o2.insert(x, p)
        if use_ls:
            _local_search(o2, rng, end, 1)
        M2 = o2.M()
        if M2 <= M or rng.random() < _math.exp(-(M2 - M) / temp):
            o, M = o2, M2
            if M < best_M:
                best_M, best_q = M, o.q.copy()
    return best_M, [int(v) for v in best_q]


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
    best_M, seq = _igls(A, L, lb, end, rng, _USE_LS)
    return workload.get_opt_seq_cost(seq), seq

