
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


def _local_search(o, rng, end, max_pass=_LS_PASSES):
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
