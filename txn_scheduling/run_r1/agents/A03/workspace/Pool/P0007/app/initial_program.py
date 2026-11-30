import random

from txn_simulator import Workload
from workloads import WORKLOAD_1, WORKLOAD_2, WORKLOAD_3

# EVOLVE-BLOCK-START

import time as _time
import math as _math
import numpy as _np

_CALLS = {'n': 0, 't0': None}
_TOTAL_BUDGET = 540.0   # seconds for the whole program (limit 600)
_LATER_RESERVE = 100.0  # seconds kept for each later call of get_random_costs (3 calls)


def _compile(workload):
    n = workload.num_txns
    keyid = {}
    per = []
    for ops in workload.txns:
        d = {}
        ln = ops[0][3] if ops else 1
        for (o, k, p, _) in ops:
            kid = keyid.setdefault(k, len(keyid))
            e = d.setdefault(kid, [10**6, 10**6, -10**6, -10**6])  # rmin, wmin, amax, wmax
            if o == 'w':
                e[1] = min(e[1], p); e[3] = max(e[3], p)
            else:
                e[0] = min(e[0], p)
            e[2] = max(e[2], p)
        per.append((d, ln))
    K = len(keyid)
    m = max(1, max(len(d) for d, _ in per))
    NO = -10**6
    KI = _np.full((n, m), K, dtype=_np.int64)
    RC = _np.full((n, m), NO, dtype=_np.int64)   # start >= maxwrite[k] + RC
    WC = _np.full((n, m), NO, dtype=_np.int64)   # start >= maxaccess[k] + WC
    AU = _np.full((n, m), NO, dtype=_np.int64)   # maxaccess[k] <- start + AU
    WU = _np.full((n, m), NO, dtype=_np.int64)   # maxwrite[k]  <- start + WU
    LN = _np.zeros(n, dtype=_np.int64)
    for j, (d, ln) in enumerate(per):
        LN[j] = ln
        for c, (kid, (rmin, wmin, amax, wmax)) in enumerate(sorted(d.items())):
            KI[j, c] = kid
            if rmin < 10**6: RC[j, c] = 2 - rmin
            if wmin < 10**6: WC[j, c] = 2 - wmin
            AU[j, c] = amax - 1
            if wmax > -10**6: WU[j, c] = wmax - 1
    return dict(n=n, K=K, KI=KI, RC=RC, WC=WC, AU=AU, WU=WU, LN=LN, per=per)


def _batch_cost(C, seqs):
    """Makespans of the rows of seqs (B, n); same result as Workload.get_opt_seq_cost."""
    B, n = seqs.shape
    K1 = C['K'] + 1
    KI, RC, WC, AU, WU, LN = C['KI'], C['RC'], C['WC'], C['AU'], C['WU'], C['LN']
    NEG = -10**7
    mw = _np.full(B * K1, NEG, dtype=_np.int64)
    ma = _np.full(B * K1, NEG, dtype=_np.int64)
    off = (_np.arange(B, dtype=_np.int64) * K1)[:, None]
    M = _np.zeros(B, dtype=_np.int64)
    for k in range(n):
        j = seqs[:, k]
        idx = KI[j] + off
        a = mw[idx] + RC[j]
        b = ma[idx] + WC[j]
        s = _np.maximum(_np.maximum(a, b).max(1), 1)
        sc = s[:, None]
        _np.maximum(ma[idx], sc + AU[j], out=a); ma[idx] = a
        _np.maximum(mw[idx], sc + WU[j], out=b); mw[idx] = b
        _np.maximum(M, s + LN[j] - 1, out=M)
    return M


def _lower_bound(workload, C):
    """Valid lower bound: longest transaction, and for each key the transactions writing it
    (pairwise conflicting, so any order chains them): min Hamiltonian path DP for small sets."""
    lb = int(C['LN'].max())
    writers = {}
    for t, ops in enumerate(workload.txns):
        for (o, k, p, _) in ops:
            if o == 'w':
                writers.setdefault(k, set()).add(t)
    def w(i, j):
        best = None
        for (oi, ki, pi, _) in workload.txns[i]:
            for (oj, kj, pj, _) in workload.txns[j]:
                if ki == kj and (oi == 'w' or oj == 'w'):
                    v = pi - pj + 1
                    if best is None or v > best: best = v
        return best
    INF = 10**9
    for k, S in writers.items():
        S = sorted(S)
        m = len(S)
        if m < 2 or m > 60:
            continue
        W = [[w(S[a], S[b]) if a != b else 0 for b in range(m)] for a in range(m)]
        if m > 11:   # path through all m: at least (m-1) times the cheapest edge plus a length
            wmin = min(W[a][b] for a in range(m) for b in range(m) if a != b)
            lb = max(lb, (m - 1) * wmin + min(int(C['LN'][t]) for t in S))
            continue
        dp = [[INF] * m for _ in range(1 << m)]
        for a in range(m): dp[1 << a][a] = 0
        for mask in range(1, 1 << m):
            row = dp[mask]
            for a in range(m):
                c = row[a]
                if c >= INF: continue
                Wa = W[a]
                for b in range(m):
                    if mask >> b & 1: continue
                    v = c + Wa[b]
                    nm = mask | (1 << b)
                    if v < dp[nm][b]: dp[nm][b] = v
        full = (1 << m) - 1
        lb = max(lb, min(dp[full][a] + int(C['LN'][S[a]]) for a in range(m)))
    return lb


def _moves(cur, B, rng, n):
    ar = _np.arange(n)
    I = _np.tile(ar, (B, 1))
    typ = rng.random(B)
    a = rng.integers(0, n, B); b = rng.integers(0, n, B)
    for t in range(B):
        x = int(a[t]); y = int(b[t])
        if x == y: y = (y + 1) % n
        if typ[t] < 0.7:            # relocate one transaction
            if x < y:
                I[t, x:y] = ar[x + 1:y + 1]; I[t, y] = x
            else:
                I[t, y + 1:x + 1] = ar[y:x]; I[t, y] = x
        elif typ[t] < 0.9:          # swap two transactions
            I[t, x] = y; I[t, y] = x
        else:                       # relocate a block of 2..4
            L = int(rng.integers(2, 5))
            if x + L > n: x = n - L
            rest = _np.concatenate([ar[:x], ar[x + L:]])
            y = y % (n - L + 1)
            I[t] = _np.concatenate([rest[:y], ar[x:x + L], rest[y:]])
    return cur[I]


def _anneal(C, seq0, deadline, T0, T1, rng, lb, Bmin=48, Bmax=128):
    n = C['n']
    cur = _np.array(seq0, dtype=_np.int64)
    cc = int(_batch_cost(C, cur[None, :])[0])
    best = cc; bseq = cur.copy()
    t0 = _time.time(); span = max(1e-3, deadline - t0)
    acc = 0.05
    while best > lb:
        now = _time.time()
        if now >= deadline: break
        T = T0 * (T1 / T0) ** ((now - t0) / span)
        B = int(min(Bmax, max(Bmin, 2.0 / max(acc, 1e-3))))
        cand = _moves(cur, B, rng, n)
        costs = _batch_cost(C, cand)
        ok = (costs <= cc) | (rng.random(B) < _np.exp(-(costs - cc) / T))
        if ok.any():
            f = int(_np.argmax(ok))
            cur = cand[f]; cc = int(costs[f])
            acc = 0.9 * acc + 0.1 / (f + 1)
            if cc < best:
                best = cc; bseq = cur.copy()
        else:
            acc = 0.9 * acc + 0.1 / (2 * B)
    return best, bseq


def get_best_schedule(workload, num_seqs):
    """Simulated annealing over transaction orders (relocate / swap / block moves), costs computed
    by a vectorised re-implementation of get_opt_seq_cost, using most of the time limit."""
    now = _time.time()
    if _CALLS['t0'] is None:
        _CALLS['t0'] = now
    _CALLS['n'] += 1
    later = max(0, 3 - _CALLS['n'])
    end_all = _CALLS['t0'] + _TOTAL_BUDGET
    deadline = min(end_all - _LATER_RESERVE * later, end_all)
    C = _compile(workload)
    lb = _lower_bound(workload, C)
    rng = _np.random.default_rng()
    seq0 = rng.permutation(C['n'])
    best, bseq = _anneal(C, seq0, deadline, 3.0, 0.05, rng, lb)
    sched = [int(x) for x in bseq]
    return workload.get_opt_seq_cost(sched), sched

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
