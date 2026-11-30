import time as _time
import numpy as _np

_NEG = -10 ** 6
_CLOCK = {"start": None}
_TOTAL_BUDGET = 510.0  # seconds shared by all calls of one program run (limit is 600)


def _build(workload):
    """Exact pairwise form of get_opt_seq_cost: if i precedes j and they conflict,
    start_j >= start_i + W[i, j]; makespan = max(start + len - 1), start >= 1."""
    n = workload.num_txns
    L = _np.ones(n, dtype=_np.int64)
    acc = []
    for t in range(n):
        d = {}
        for (ty, k, p, ln) in workload.txns[t]:
            d.setdefault(k, []).append((ty == "w", p))
            L[t] = ln
        acc.append(d)
    W = _np.full((n, n), _NEG, dtype=_np.int64)
    for i in range(n):
        for j in range(n):
            if i == j:
                continue
            best = _NEG
            for k, oi in acc[i].items():
                oj = acc[j].get(k)
                if oj is None:
                    continue
                for (wi, pi) in oi:
                    for (wj, pj) in oj:
                        if (wi or wj) and pi - pj + 1 > best:
                            best = pi - pj + 1
            W[i, j] = best
    return W, L, acc


def _lower_bound(W, L, acc):
    """Max of the longest txn and, per key, the chain forced by its writers (they conflict pairwise)."""
    lb = int(L.max())
    writers = {}
    for t, d in enumerate(acc):
        for k, ops in d.items():
            if any(w for (w, _) in ops):
                writers.setdefault(k, []).append(t)
    for k, ts in writers.items():
        if len(ts) < 2:
            continue
        idx = _np.array(ts)
        sub = W[_np.ix_(idx, idx)]
        off = sub[~_np.eye(len(ts), dtype=bool)]
        mw = int(off.min())
        if mw > 0:
            lb = max(lb, 1 + (len(ts) - 1) * mw + int(L[idx].min()) - 1)
    return lb


def _heads(seq, W):
    n = len(seq)
    Wp = W[_np.ix_(seq, seq)]
    S = _np.ones(n, dtype=_np.int64)
    for k in range(1, n):
        v = (S[:k] + Wp[:k, k]).max()
        if v > 1:
            S[k] = v
    return S


def _tails(seq, W, L):
    n = len(seq)
    Wp = W[_np.ix_(seq, seq)]
    Q = L[seq] - 1
    for k in range(n - 2, -1, -1):
        v = (Wp[k, k + 1:] + Q[k + 1:]).max()
        if v > Q[k]:
            Q[k] = v
    return Q


def _cost(seq, W, L):
    seq = _np.asarray(seq)
    return int((_heads(seq, W) + L[seq] - 1).max())


def _insertion_costs(rest, t, W, L):
    """Exact makespan of inserting t at every position 0..len(rest) of the order rest.
    Paths avoiding t do not depend on where t goes, so only the path through t changes."""
    rest = _np.asarray(rest)
    S = _heads(rest, W)
    Q = _tails(rest, W, L)
    M0 = int((S + L[rest] - 1).max())
    H = _np.empty(len(rest) + 1, dtype=_np.int64)
    H[0] = 1
    H[1:] = _np.maximum(_np.maximum.accumulate(S + W[rest, t]), 1)
    B = W[t, rest] + Q
    T = _np.empty(len(rest) + 1, dtype=_np.int64)
    T[-1] = L[t] - 1
    T[:-1] = _np.maximum(_np.maximum.accumulate(B[::-1])[::-1], L[t] - 1)
    return _np.maximum(M0, H + T)


def get_best_schedule(workload, num_seqs):
    """Best-insertion construction, then relocate descent (each move removes a txn and
    reinserts it at its exactly-costed best position, ties broken at random) with
    segment-shuffle kicks from the best order; stops at a lower bound or when its
    share of the time budget is spent."""
    now = _time.time()
    if _CLOCK["start"] is None:
        _CLOCK["start"] = now
    remaining = _TOTAL_BUDGET - (now - _CLOCK["start"])
    deadline = now + max(1.0, 0.6 * remaining)
    rng = random.Random()
    n = workload.num_txns
    if n <= 1:
        seq = list(range(n))
        return (workload.get_opt_seq_cost(seq) if n else 0), seq
    W, L, acc = _build(workload)
    lb = _lower_bound(W, L, acc)

    def construct():
        order = list(range(n))
        rng.shuffle(order)
        seq = [order[0]]
        for t in order[1:]:
            ic = _insertion_costs(seq, t, W, L)
            ps = _np.flatnonzero(ic == ic.min())
            seq.insert(int(ps[rng.randrange(len(ps))]), t)
        return seq

    seq = construct()
    cur = _cost(seq, W, L)
    best, bseq = cur, seq[:]
    it = since = 0
    while best > lb:
        it += 1
        if (it & 31) == 0:
            tnow = _time.time()
            if tnow > deadline:
                break
        t = seq.pop(rng.randrange(n))
        ic = _insertion_costs(seq, t, W, L)
        m = int(ic.min())
        ps = _np.flatnonzero(ic == m)
        seq.insert(int(ps[rng.randrange(len(ps))]), t)
        cur = m
        since += 1
        if cur < best:
            best, bseq, since = cur, seq[:], 0
        if since > 3000:
            seq = bseq[:]
            seg_len = min(8, n)
            a = rng.randrange(n - seg_len + 1)
            seg = seq[a:a + seg_len]
            rng.shuffle(seg)
            seq[a:a + seg_len] = seg
            cur = _cost(seq, W, L)
            since = 0
    return workload.get_opt_seq_cost(bseq), bseq
