import random

from txn_simulator import Workload
from workloads import WORKLOAD_1, WORKLOAD_2, WORKLOAD_3

# EVOLVE-BLOCK-START

import time as _time
import numpy as _np

_NEG = -10 ** 6
_CLOCK = {"start": None}
_TOTAL_BUDGET = 540.0  # seconds shared by all calls of one program run (limit is 600)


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


def _block_matrix(seq, W, L, b):
    """C[r, g]: exact makespan after moving the block at positions r..r+b-1 to just before
    position g (g in 0..n, original coordinates; g in [r, r+b] is the identity). Rows r > n-b invalid."""
    seq = _np.asarray(seq); n = len(seq)
    Wp = W[_np.ix_(seq, seq)]; Lp = L[seq]
    S = _np.empty((n, n), dtype=_np.int64)
    S[0] = 1; S[0, 0] = _NEG
    for k in range(1, n):
        v = (S[:k] + Wp[:k, k, None]).max(axis=0)
        _np.maximum(v, 1, out=v); v[max(0, k - b + 1):k + 1] = _NEG; S[k] = v
    Q = _np.empty((n, n), dtype=_np.int64)
    Q[n-1] = Lp[n-1] - 1; Q[n-1, max(0, n - b):] = _NEG
    for k in range(n-2, -1, -1):
        v = (Q[k+1:] + Wp[k, k+1:, None]).max(axis=0)
        _np.maximum(v, Lp[k] - 1, out=v); v[max(0, k - b + 1):k + 1] = _NEG; Q[k] = v
    MR = (S + (Lp - 1)[:, None]).max(axis=0)
    nr = n - b + 1; rr = _np.arange(nr)
    Se = []
    for j in range(b):
        Wj = Wp[:, j:j + nr]                       # Wj[m, r] = W[pi_m, e_j(r)]
        A = S[:, :nr] + Wj
        P = _np.empty((n + 1, nr), dtype=_np.int64); P[0] = 1
        P[1:] = _np.maximum(_np.maximum.accumulate(A, axis=0), 1)
        for i in range(j):
            P = _np.maximum(P, Se[i] + Wp[rr + i, rr + j][None, :])
        Se.append(P)
    Touts = {}
    for j in range(b - 1, -1, -1):
        Bj = Q[:, :nr] + Wp.T[:, j:j + nr]          # W[e_j, pi_m] + Q[m, r]
        T = _np.empty((n + 1, nr), dtype=_np.int64); T[n] = Lp[rr + j] - 1
        T[:n] = _np.maximum(_np.maximum.accumulate(Bj[::-1], axis=0)[::-1], (Lp[rr + j] - 1)[None, :])
        for i in range(j + 1, b):
            T = _np.maximum(T, Touts[i] + Wp[rr + j, rr + i][None, :])
        Touts[j] = T
        val = Se[j] + T
        through = val if j == b - 1 else _np.maximum(through, val)
    C = _np.maximum(MR[None, :nr], through)        # (n+1, nr)
    return C.T

def _apply_block(seq, r, b, g):
    seq = list(seq); blk = seq[r:r+b]
    if g > r: return seq[:r] + seq[r+b:g] + blk + seq[g:]
    return seq[:g] + blk + seq[g:r] + seq[r+b:]


def _layer_construction(workload, W, L, rng, deadline):
    """Key-rank layer construction (idea from pool candidate P0001, reimplemented): rank the keys; a txn whose
    first keyed op's key ranks below its last keyed op's key goes to the first layer, the others to the second;
    the first layer is sorted by decreasing rank of the first key, the second by increasing rank, so that readers
    of a key tend to precede its writers. The ranking is improved by swap hill-climbing on the exact cost.
    Applied to every workload; it is only a candidate start, kept if its exact cost is best."""
    n = workload.num_txns
    keys = {}
    fl = []
    for t in range(n):
        ops = workload.txns[t]
        if not ops:
            return None
        a = keys.setdefault(ops[0][1], len(keys))
        b = keys.setdefault(ops[-1][1], len(keys))
        fl.append((a, b))
    nk = len(keys)
    if nk < 2:
        return None

    def build(rank):
        l0 = [t for t in range(n) if rank[fl[t][0]] < rank[fl[t][1]]]
        l1 = [t for t in range(n) if rank[fl[t][0]] >= rank[fl[t][1]]]
        l0.sort(key=lambda t: (-rank[fl[t][0]], rank[fl[t][1]]))
        l1.sort(key=lambda t: (rank[fl[t][0]], rank[fl[t][1]]))
        return l0 + l1

    best = None
    while _time.time() < deadline:
        rank = list(range(nk))
        rng.shuffle(rank)
        seq = build(rank)
        c = _cost(seq, W, L)
        for _ in range(300):
            if _time.time() > deadline:
                break
            i, j = rng.randrange(nk), rng.randrange(nk)
            if i == j:
                continue
            rank[i], rank[j] = rank[j], rank[i]
            s2 = build(rank)
            c2 = _cost(s2, W, L)
            if c2 <= c:
                c, seq = c2, s2
            else:
                rank[i], rank[j] = rank[j], rank[i]
        if best is None or c < best[0]:
            best = (c, seq)
    return best


def _insertion_construction(n, W, L, rng):
    order = list(range(n))
    rng.shuffle(order)
    seq = [order[0]]
    for t in order[1:]:
        ic = _insertion_costs(seq, t, W, L)
        ps = _np.flatnonzero(ic == ic.min())
        seq.insert(int(ps[rng.randrange(len(ps))]), t)
    return _cost(seq, W, L), seq


def get_best_schedule(workload, num_seqs):
    """Constructions (best insertion from a random order; key-rank layers), then tabu search over block moves
    (a block of 1, 2 or 3 consecutive txns moved to any other place; every such move costed exactly by
    _block_matrix): each step takes the best move whose txns are not tabu (aspiration: any move giving a new best),
    makes the moved txns tabu for a few steps, and restarts from the best order with a shuffled segment after a
    long stagnation. Stops at a lower bound computed from the input or when its time budget is spent."""
    now = _time.time()
    if _CLOCK["start"] is None:
        _CLOCK["start"] = now
    remaining = _TOTAL_BUDGET - (now - _CLOCK["start"])
    rng = random.Random()
    n = workload.num_txns
    if n <= 4:
        seq = list(range(n))
        return (workload.get_opt_seq_cost(seq) if n else 0), seq
    nops = sum(len(ops) for ops in workload.txns)
    budget = min(0.9 * remaining, max(60.0, 0.23 * nops))
    deadline = now + max(1.0, budget)
    W, L, acc = _build(workload)
    lb = _lower_bound(W, L, acc)

    cands = [_insertion_construction(n, W, L, rng)]
    if cands[0][0] > lb:
        lay = _layer_construction(workload, W, L, rng, _time.time() + 0.08 * budget)
        if lay is not None:
            cands.append(lay)
    cands.sort(key=lambda x: x[0])
    best, bseq = cands[0][0], cands[0][1][:]
    seq = bseq[:]

    sizes = [b for b in (1, 2, 3) if b < n]
    identity = {}
    for b in sizes:
        nr = n - b + 1
        m = _np.zeros((nr, n + 1), dtype=bool)
        for r in range(nr):
            m[r, r:r + b + 1] = True
        identity[b] = m
    big = 10 ** 9
    tabu_until = _np.zeros(n, dtype=_np.int64)
    it = since = 0
    while best > lb and _time.time() < deadline:
        it += 1
        tb = tabu_until[_np.asarray(seq)] > it
        opts = []
        for b in sizes:
            C = _block_matrix(seq, W, L, b)
            C[identity[b]] = big
            if C.min() >= best:
                blocked = _np.zeros(n - b + 1, dtype=bool)
                for j in range(b):
                    blocked |= tb[j:j + n - b + 1]
                C[blocked, :] = big
            opts.append((int(C.min()), b, C))
        m = min(o[0] for o in opts)
        if m >= big:
            tabu_until[:] = 0
            continue
        choices = [(b, C) for (v, b, C) in opts if v == m]
        b, C = choices[rng.randrange(len(choices))]
        cand = _np.argwhere(C == m)
        r, g = (int(x) for x in cand[rng.randrange(len(cand))])
        moved = seq[r:r + b]
        seq = _apply_block(seq, r, b, g)
        for t in moved:
            tabu_until[t] = it + 8 + rng.randrange(9)
        since += 1
        if m < best:
            best, bseq, since = m, seq[:], 0
        if since > 1000:
            seq = bseq[:]
            seg_len = min(8, n)
            a = rng.randrange(n - seg_len + 1)
            seg = seq[a:a + seg_len]
            rng.shuffle(seg)
            seq[a:a + seg_len] = seg
            since = 0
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
