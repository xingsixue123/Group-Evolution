import random

from txn_simulator import Workload
from workloads import WORKLOAD_1, WORKLOAD_2, WORKLOAD_3

# EVOLVE-BLOCK-START

import math
import time

_T0 = time.time()          # module import time: the start of this evaluation
_DEADLINE = _T0 + 545.0    # all three workloads must finish well inside the 600 s limit
_T_HI, _T_LO = 1.0, 0.15


def _compile(workload):
    """Per transaction: (reads [(key, offset)], writes [(key, offset)], length) with keys renamed to 0..K-1."""
    kid = {}
    txns = []
    for ops in workload.txns:
        rd, wr = [], []
        L = ops[0][3] if ops else 1
        for (o, k, p, l) in ops:
            ki = kid.setdefault(k, len(kid))
            (wr if o == "w" else rd).append((ki, p - 1))
        txns.append((tuple(rd), tuple(wr), L))
    return txns, len(kid)


def _make_cost(txns, nk):
    """Exact re-implementation of Workload.get_opt_seq_cost: a write waits for every earlier access of its key,
    a read for every earlier write; the makespan is the latest end."""
    def cost(seq):
        lastA = [-1] * nk
        lastW = [-1] * nk
        ms = 0
        for j in seq:
            rd, wr, L = txns[j]
            s = 0
            for k, p in rd:
                v = lastW[k] - p
                if v >= s:
                    s = v + 1
            for k, p in wr:
                v = lastA[k] - p
                if v >= s:
                    s = v + 1
            for k, p in rd:
                t = s + p
                if t > lastA[k]:
                    lastA[k] = t
            for k, p in wr:
                t = s + p
                if t > lastA[k]:
                    lastA[k] = t
                if t > lastW[k]:
                    lastW[k] = t
            if s + L > ms:
                ms = s + L
        return ms
    return cost


def _lower_bound(txns):
    """Valid lower bound: the longest transaction, and for a set of pairwise conflicting transactions whose
    start gaps are forced to be >= 1 in both orders, the sum of the smallest forced gaps (a path through the set)."""
    n = len(txns)
    lb = max(t[2] for t in txns)
    ops = []
    for rd, wr, L in txns:
        d = {}
        for k, p in rd:
            d.setdefault(k, []).append((p, False))
        for k, p in wr:
            d.setdefault(k, []).append((p, True))
        ops.append(d)

    def lag(i, j):  # start_j - start_i >= lag(i, j) when i precedes j
        best = None
        for k, li in ops[i].items():
            lj = ops[j].get(k)
            if lj is None:
                continue
            for p, wi in li:
                for q, wj in lj:
                    if wi or wj:
                        v = p - q + 1
                        if best is None or v > best:
                            best = v
        return best

    if n > 400:
        return lb
    m = [[0] * n for _ in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            a, b = lag(i, j), lag(j, i)
            if a is not None and b is not None and a >= 1 and b >= 1:
                m[i][j] = m[j][i] = min(a, b)
    for v in range(n):
        cl = [v]
        cand = sorted((u for u in range(n) if m[v][u] >= 1), key=lambda u: -m[v][u])
        for u in cand:
            if all(m[u][w] >= 1 for w in cl):
                cl.append(u)
        if len(cl) < 2:
            continue
        mins = [min(m[a][b] for b in cl if b != a) for a in cl]
        path = sum(mins) - max(mins)
        minlen = min(txns[a][2] for a in cl)
        lb = max(lb, 1 + path + minlen - 1)
    return lb


def _layer_orders(txns, nk, cost, rng, restarts, deadline):
    """Construction for transactions that read a key first and write a key last: rank the keys; transactions whose
    first key ranks below their last key go first (readers of a key before its writers), the rest after; the key
    ranking is improved by swap hill-climbing. Returns the best order found (or None if not applicable)."""
    firsts = []
    for rd, wr, L in txns:
        allops = sorted([(p, k) for k, p in rd] + [(p, k) for k, p in wr])
        if not allops:
            return None
        firsts.append((allops[0][1], allops[-1][1]))
    n = len(txns)

    def build(rank):
        l0 = [t for t in range(n) if rank[firsts[t][0]] < rank[firsts[t][1]]]
        l1 = [t for t in range(n) if rank[firsts[t][0]] >= rank[firsts[t][1]]]
        l0.sort(key=lambda t: (-rank[firsts[t][0]], firsts[t][1]))
        l1.sort(key=lambda t: (rank[firsts[t][0]], firsts[t][1]))
        return l0 + l1

    best, bestseq = None, None
    for _ in range(restarts):
        if time.time() > deadline:
            break
        rank = list(range(nk))
        rng.shuffle(rank)
        seq = build(rank)
        c = cost(seq)
        for _ in range(400):
            i, j = rng.randrange(nk), rng.randrange(nk)
            r2 = rank[:]
            r2[i], r2[j] = r2[j], r2[i]
            s2 = build(r2)
            c2 = cost(s2)
            if c2 <= c:
                rank, c, seq = r2, c2, s2
        if best is None or c < best:
            best, bestseq = c, seq
    return best, bestseq


def _anneal(seq, cost, rng, seconds, t_hi, t_lo, lb):
    """Simulated annealing over insertion moves (remove one transaction, reinsert it elsewhere); geometric
    temperature from t_hi to t_lo over the time budget; returns the best order seen."""
    n = len(seq)
    cur = cost(seq)
    best, bestseq = cur, seq[:]
    t0 = time.time()
    it = 0
    temp = t_hi
    while best > lb:
        if it & 255 == 0:
            frac = (time.time() - t0) / seconds
            if frac >= 1.0:
                break
            temp = t_hi * (t_lo / t_hi) ** frac
        it += 1
        i = rng.randrange(n)
        j = rng.randrange(n - 1)
        if j >= i:
            j += 1
        s2 = seq[:]
        x = s2.pop(i)
        s2.insert(j, x)
        c2 = cost(s2)
        d = c2 - cur
        if d <= 0 or rng.random() < math.exp(-d / temp):
            seq, cur = s2, c2
            if cur < best:
                best, bestseq = cur, seq[:]
    return best, bestseq



class _Kernel:
    """Longest-path view of the cost model. With S the 1-based start of each transaction, a transaction i placed
    before a conflicting j forces S_j >= S_i + D[i, j]; the makespan is max(S_j + L_j - 1). heads() gives S along an
    order, tails() the longest path from each start to the end, and scan(seq, t) the exact makespan of re-inserting t
    at every position: max(makespan without t, best path through t) from prefix/suffix maxima."""

    def __init__(self, txns, nk):
        import numpy as np
        self.np = np
        self.txns, self.nk = txns, nk
        n = len(txns)
        NEG = -10 ** 6
        self.NEG = NEG
        ops = []
        for rd, wr, L in txns:
            d = {}
            for k, p in rd:
                d.setdefault(k, []).append((p, False))
            for k, p in wr:
                d.setdefault(k, []).append((p, True))
            ops.append(d)
        D = np.full((n, n), NEG, dtype=np.int64)
        for i in range(n):
            oi = ops[i]
            for j in range(n):
                if i == j:
                    continue
                b = NEG
                oj = ops[j]
                for k, li in oi.items():
                    lj = oj.get(k)
                    if lj is None:
                        continue
                    for p, wi in li:
                        for q, wj in lj:
                            if (wi or wj) and p - q + 1 > b:
                                b = p - q + 1
                D[i, j] = b
        self.D = D
        self.L = [t[2] for t in txns]

    def heads(self, seq):
        txns = self.txns
        A = [-1] * self.nk
        W = [-1] * self.nk
        ms = 0
        H = []
        for j in seq:
            rd, wr, L = txns[j]
            s = 0
            for k, p in rd:
                v = W[k] - p
                if v >= s:
                    s = v + 1
            for k, p in wr:
                v = A[k] - p
                if v >= s:
                    s = v + 1
            for k, p in rd:
                t = s + p
                if t > A[k]:
                    A[k] = t
            for k, p in wr:
                t = s + p
                if t > A[k]:
                    A[k] = t
                if t > W[k]:
                    W[k] = t
            H.append(s + 1)
            if s + L > ms:
                ms = s + L
        return H, ms

    def tails(self, seq):
        txns = self.txns
        NEG = self.NEG
        BA = [NEG] * self.nk
        BW = [NEG] * self.nk
        Q = [0] * len(seq)
        for pos in range(len(seq) - 1, -1, -1):
            rd, wr, L = txns[seq[pos]]
            q = L - 1
            for k, p in rd:
                v = p + 1 + BW[k]
                if v > q:
                    q = v
            for k, p in wr:
                v = p + 1 + BA[k]
                if v > q:
                    q = v
            Q[pos] = q
            for k, p in rd:
                v = q - p
                if v > BA[k]:
                    BA[k] = v
            for k, p in wr:
                v = q - p
                if v > BA[k]:
                    BA[k] = v
                if v > BW[k]:
                    BW[k] = v
        return Q

    def scan(self, seq, t):
        np = self.np
        s2 = [x for x in seq if x != t]
        H, ms = self.heads(s2)
        Q = self.tails(s2)
        idx = np.array(s2, dtype=np.int64)
        m = len(s2)
        pre = np.ones(m + 1, dtype=np.int64)
        suf = np.full(m + 1, self.L[t] - 1, dtype=np.int64)
        if m:
            a = np.array(H, dtype=np.int64) + self.D[idx, t]
            pre[1:] = np.maximum(np.maximum.accumulate(a), 1)
            b = self.D[t, idx] + np.array(Q, dtype=np.int64)
            suf[:-1] = np.maximum(np.maximum.accumulate(b[::-1])[::-1], self.L[t] - 1)
        return s2, np.maximum(pre + suf, ms)


def _gibbs(kern, seq, seconds, t_hi, t_lo, rng, lb):
    """Annealing over full relocation neighbourhoods: pick a transaction, compute the exact makespan of every
    re-insertion position, sample one with Boltzmann weights exp(-(cost - min)/T); T falls geometrically with time."""
    np = kern.np
    n = len(seq)
    cur = kern.heads(seq)[1]
    best, bestseq = cur, seq[:]
    t0 = time.time()
    it = 0
    temp = t_hi
    while best > lb:
        if it & 63 == 0:
            frac = (time.time() - t0) / seconds
            if frac >= 1.0:
                break
            temp = t_hi * (t_lo / t_hi) ** frac
        it += 1
        t = rng.randrange(n)
        s2, costs = kern.scan(seq, t)
        w = np.exp((costs.min() - costs) / temp)
        c = np.cumsum(w)
        r = int(np.searchsorted(c, rng.random() * c[-1], side="right"))
        if r > n - 1:
            r = n - 1
        s2.insert(r, t)
        seq = s2
        cur = int(costs[r])
        if cur < best:
            best, bestseq = cur, seq[:]
    return best, bestseq


def get_best_schedule(workload, num_seqs):
    """Returns (makespan, schedule): constructions (a random order and the key-rank layer construction), then
    annealing over exact full relocation scans, with a time budget that grows with the number of operations."""
    import random as _random
    rng = _random.Random()
    txns, nk = _compile(workload)
    n = len(txns)
    cost = _make_cost(txns, nk)
    lb = _lower_bound(txns)
    nops = sum(len(rd) + len(wr) for rd, wr, L in txns)
    now = time.time()
    budget = min(0.27 * nops, max(1.0, _DEADLINE - now - 60.0))

    seq = list(range(n))
    rng.shuffle(seq)
    best, bestseq = cost(seq), seq
    if n < 2:
        return workload.get_opt_seq_cost(bestseq), bestseq
    lay = _layer_orders(txns, nk, cost, rng, 200, now + 0.1 * budget)
    if lay is not None and lay[1] is not None and lay[0] < best:
        best, bestseq = lay
    remaining = budget - (time.time() - now)
    if best > lb and remaining > 0:
        kern = _Kernel(txns, nk)
        remaining = budget - (time.time() - now)
        b, s = _gibbs(kern, bestseq[:], max(0.5, remaining), _T_HI, _T_LO, rng, lb)
        if b < best:
            best, bestseq = b, s
    return workload.get_opt_seq_cost(bestseq), bestseq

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
