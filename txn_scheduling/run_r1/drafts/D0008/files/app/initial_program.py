import random

from txn_simulator import Workload
from workloads import WORKLOAD_1, WORKLOAD_2, WORKLOAD_3

# EVOLVE-BLOCK-START

import math
import random
import time

import numpy as np

_BIG = 1 << 20
_CLOCK = {"t0": None}
_TOTAL_BUDGET = 560.0      # seconds for all calls together (the task allows 600 per evaluation)


class _Engine:
    """Exact re-implementation of Workload.get_opt_seq_cost.

    Per key k the simulator keeps W[k] = latest write time and A[k] = latest access time; a write at time t
    needs t > A[k], a read needs t > W[k]; a txn starts at s >= 1 and its op at position p runs at s+p-1.
    Ops of one txn on the same key are merged: (k, 2-min write pos, 2-min read pos, max pos-1, max write pos-1).
    """

    def __init__(self, workload):
        keymap = {}
        txs = []
        lens = []
        for txn in workload.txns:
            L = txn[0][3] if txn else 0
            d = {}
            for (t, k, p, _) in txn:
                ki = keymap.setdefault(k, len(keymap))
                e = d.setdefault(ki, [_BIG, _BIG, -_BIG, -_BIG])
                if t == "w":
                    e[0] = min(e[0], p)
                    e[3] = max(e[3], p)
                else:
                    e[1] = min(e[1], p)
                e[2] = max(e[2], p)
            txs.append([(k, e[0], e[1], e[2], e[3]) for k, e in d.items()])
            lens.append(L)
        self.txs = txs
        self.lens = lens
        self.nk = len(keymap)
        self.n = len(txs)
        self.ptx = [tuple((k, 2 - pw, 2 - pr, ua - 1, uw - 1) for (k, pw, pr, ua, uw) in t) for t in txs]
        mo = max([1] + [len(t) for t in txs])
        n, nk = self.n, self.nk
        self.K = np.full((n, mo), nk, dtype=np.int64)
        self.CW = np.full((n, mo), -_BIG, dtype=np.int64)
        self.CR = np.full((n, mo), -_BIG, dtype=np.int64)
        self.UA = np.full((n, mo), -_BIG, dtype=np.int64)
        self.UW = np.full((n, mo), -_BIG, dtype=np.int64)
        for i, t in enumerate(self.ptx):
            for o, (k, cw, cr, ua, uw) in enumerate(t):
                self.K[i, o] = k
                self.CW[i, o] = cw
                self.CR[i, o] = cr
                self.UA[i, o] = ua
                self.UW[i, o] = uw
        self.Lm1 = np.array(lens, dtype=np.int64) - 1
        self.KK = np.concatenate([self.K, self.K + (nk + 1)], axis=1)
        self.CC = np.concatenate([self.CW, self.CR], axis=1)
        self.UU = np.concatenate([self.UA, self.UW], axis=1)

    def cost2(self, seq):
        """(makespan, sum of end times) of the order seq."""
        W = [0] * self.nk
        A = [0] * self.nk
        ms = 0
        se = 0
        ptx = self.ptx
        lens = self.lens
        for i in seq:
            s = 1
            t = ptx[i]
            for (k, cw, cr, ua, uw) in t:
                v = A[k] + cw
                if v > s:
                    s = v
                v = W[k] + cr
                if v > s:
                    s = v
            for (k, cw, cr, ua, uw) in t:
                v = s + ua
                if v > A[k]:
                    A[k] = v
                v = s + uw
                if v > W[k]:
                    W[k] = v
            e = s + lens[i] - 1
            se += e
            if e > ms:
                ms = e
        return ms, se

    def starts(self, seq):
        """Start times and, per txn, the earlier txn that fixed its start (-1 if none)."""
        nk = self.nk
        W = [(0, -1)] * nk
        A = [(0, -1)] * nk
        S = {}
        par = {}
        for i in seq:
            s = 1
            who = -1
            for (k, cw, cr, ua, uw) in self.ptx[i]:
                v = A[k][0] + cw
                if v > s:
                    s = v
                    who = A[k][1]
                v = W[k][0] + cr
                if v > s:
                    s = v
                    who = W[k][1]
            S[i] = s
            par[i] = who
            for (k, cw, cr, ua, uw) in self.ptx[i]:
                v = s + ua
                if v > A[k][0]:
                    A[k] = (v, i)
                v = s + uw
                if v > W[k][0]:
                    W[k] = (v, i)
        return S, par

    def probe_multi(self, P, X):
        """ms, se of shape (len(X), len(P)+1): X[a] inserted at position r of P (numpy, all at once).

        State per row: [A | W] in one array; row r * q + a holds P[:r] + [X[a]] + P[r:t] at step t."""
        m = len(P)
        q = len(X)
        nk1 = self.nk + 1
        B = (m + 1) * q
        S = np.zeros((B, 2 * nk1), dtype=np.int64)
        ms = np.zeros(B, dtype=np.int64)
        se = np.zeros(B, dtype=np.int64)
        KK, CC, UU, Lm1 = self.KK, self.CC, self.UU, self.Lm1
        Xa = np.asarray(X, dtype=np.int64)
        KX, CX, UX, LX = KK[Xa], CC[Xa], UU[Xa], Lm1[Xa]
        qr = np.arange(q)[:, None]
        Sb = np.zeros(2 * nk1, dtype=np.int64)
        msb = 0
        seb = 0
        for t in range(m + 1):
            lo = t * q
            hi = lo + q
            S[lo:hi] = Sb
            ms[lo:hi] = msb
            se[lo:hi] = seb
            if t > 0:
                tx = P[t - 1]
                Kt = KK[tx]
                Sa = S[:lo]
                g = Sa[:, Kt]
                s = np.maximum((g + CC[tx]).max(1), 1)
                Sa[:, Kt] = np.maximum(g, s[:, None] + UU[tx])
                e = s + Lm1[tx]
                np.maximum(ms[:lo], e, out=ms[:lo])
                se[:lo] += e
            Sx = S[lo:hi]
            g = Sx[qr, KX]
            s = np.maximum((g + CX).max(1), 1)
            Sx[qr, KX] = np.maximum(g, s[:, None] + UX)
            e = s + LX
            np.maximum(ms[lo:hi], e, out=ms[lo:hi])
            se[lo:hi] += e
            if t < m:
                tx = P[t]
                Kt = KK[tx]
                g = Sb[Kt]
                s = max(1, int((g + CC[tx]).max()))
                Sb[Kt] = np.maximum(g, s + UU[tx])
                e = s + int(Lm1[tx])
                if e > msb:
                    msb = e
                seb += e
        return ms.reshape(m + 1, q).T, se.reshape(m + 1, q).T

    def probe_block(self, P, seg):
        """ms, se of length len(P)+1: the block seg (kept in order) inserted at position r of P."""
        m = len(P)
        nk1 = self.nk + 1
        B = m + 1
        S = np.zeros((B, 2 * nk1), dtype=np.int64)
        ms = np.zeros(B, dtype=np.int64)
        se = np.zeros(B, dtype=np.int64)
        KK, CC, UU, Lm1 = self.KK, self.CC, self.UU, self.Lm1
        Sb = np.zeros(2 * nk1, dtype=np.int64)
        msb = 0
        seb = 0
        for t in range(m + 1):
            if t > 0:
                tx = P[t - 1]
                Kt = KK[tx]
                Sa = S[:t]
                g = Sa[:, Kt]
                s = np.maximum((g + CC[tx]).max(1), 1)
                Sa[:, Kt] = np.maximum(g, s[:, None] + UU[tx])
                e = s + Lm1[tx]
                np.maximum(ms[:t], e, out=ms[:t])
                se[:t] += e
            row = Sb.copy()
            mr = msb
            sr = seb
            for tx in seg:
                Kt = KK[tx]
                g = row[Kt]
                s = max(1, int((g + CC[tx]).max()))
                row[Kt] = np.maximum(g, s + UU[tx])
                e = s + int(Lm1[tx])
                if e > mr:
                    mr = e
                sr += e
            S[t] = row
            ms[t] = mr
            se[t] = sr
            if t < m:
                tx = P[t]
                Kt = KK[tx]
                g = Sb[Kt]
                s = max(1, int((g + CC[tx]).max()))
                Sb[Kt] = np.maximum(g, s + UU[tx])
                e = s + int(Lm1[tx])
                if e > msb:
                    msb = e
                seb += e
        return ms, se

    def lower_bound(self):
        """A valid lower bound on the makespan of every order (general, from the cost model)."""
        lb = max([1] + self.lens)
        txs, lens = self.txs, self.lens
        by_key = [[] for _ in range(self.nk)]
        for i, t in enumerate(txs):
            for (k, pw, pr, ua, uw) in t:
                by_key[k].append(i)
        info = [dict((k, (pw, pr, ua, uw)) for (k, pw, pr, ua, uw) in t) for t in txs]

        def d(i, j):
            # smallest start offset of j after i (both orders conflict-checked by the caller)
            best = -_BIG
            for k, (pwi, pri, uai, uwi) in info[i].items():
                o = info[j].get(k)
                if o is None:
                    continue
                pwj, prj, uaj, uwj = o
                if uwi > -_BIG:
                    best = max(best, uwi - min(pwj, prj) + 1)
                if pwj < _BIG:
                    best = max(best, uai - pwj + 1)
            return best

        for k in range(self.nk):
            # per-key window bound: ops with pos >= a and tail >= b need distinct slots (reads may share one)
            ops = []
            for i in by_key[k]:
                pw, pr, ua, uw = info[i][k]
                L = lens[i]
                if pw < _BIG:
                    ops.append((True, pw, L - uw))
                if pr < _BIG:
                    ops.append((False, pr, L - pr))
            for a in set(o[1] for o in ops):
                for b in set(o[2] for o in ops):
                    S = [o for o in ops if o[1] >= a and o[2] >= b]
                    cnt = sum(1 for o in S if o[0]) + (1 if any(not o[0] for o in S) else 0)
                    if cnt:
                        lb = max(lb, a + b + cnt - 1)
            # writer chain bound: all writers of k pairwise conflict; consecutive ones are >= delta apart
            wr = [i for i in by_key[k] if info[i][k][0] < _BIG]
            if 2 <= len(wr) <= 400:
                delta = _BIG
                for x in range(len(wr)):
                    for y in range(x + 1, len(wr)):
                        i, j = wr[x], wr[y]
                        delta = min(delta, d(i, j), d(j, i))
                if delta > 0:
                    lb = max(lb, 1 + (len(wr) - 1) * delta + min(lens[i] for i in wr) - 1)
        return lb


def _alns(E, budget, rng, lb, clock=time.time, qlo=None, qhi=None, log=None):
    """Adaptive large neighbourhood search: destroy 4-12% of the order (random, segment, around the largest
    start gap on the critical path, window), repair by regret-2 insertion (positions compared by makespan,
    then sum of end times), simulated-annealing acceptance on makespan + small sum-of-ends term."""
    n = E.n
    t0 = clock()
    if n <= 1:
        return list(range(n))

    def f(sq):
        m_, s_ = E.cost2(sq)
        return m_ + s_ / (n * m_ + 1.0)

    def repair(P, R):
        """Regret-2 insertion: insert the txn whose best and second-best positions differ most."""
        R = R[:]
        while R:
            ms, se = E.probe_multi(np.asarray(P, dtype=np.int64), R)
            key = ms * (n * (max(E.lens) + int(ms.max())) + 1) + se
            bestk = key.min(1)
            if len(R) > 1:
                srt = np.sort(ms, axis=1)
                reg = srt[:, 1] - srt[:, 0]
                cand = np.flatnonzero(reg == reg.max())
            else:
                cand = np.arange(1)
            mk = bestk[cand].min()
            cand = cand[bestk[cand] == mk]
            a = int(cand[rng.randrange(len(cand))])
            pos = np.flatnonzero(key[a] == mk)
            P.insert(int(pos[rng.randrange(len(pos))]), R.pop(a))
        return P

    order = list(range(n))
    rng.shuffle(order)
    seq = [order[0]]
    for x in order[1:]:
        seq = repair(seq, [x])
    cur = f(seq)
    best = int(cur)
    bseq = seq[:]
    T0, T1 = 1.5, 0.2
    wts = [1.0] * 5
    qlo = qlo or max(2, n // 25)
    qhi = qhi or max(3, n // 8)
    while best > lb:
        el = clock() - t0
        if el > budget:
            break
        temp = T0 * (T1 / T0) ** (el / budget)
        q = min(n - 1, rng.randint(qlo, qhi))
        o = rng.choices(range(5), weights=wts)[0]
        if o == 4:
            # block move: relocate a segment of 2..q txns as a unit to its best position
            bl = rng.randint(2, max(2, q))
            a = rng.randrange(n - bl + 1)
            seg = seq[a:a + bl]
            P = seq[:a] + seq[a + bl:]
            ms, se = E.probe_block(np.asarray(P, dtype=np.int64), seg)
            key = ms * (n * (max(E.lens) + int(ms.max())) + 1) + se
            key[a] = key.max() + 1
            mk = key.min()
            pos = np.flatnonzero(key == mk)
            r = int(pos[rng.randrange(len(pos))])
            new = P[:r] + seg + P[r:]
        elif o == 0:
            idx = set(rng.sample(range(n), q))
        elif o == 1:
            a = rng.randrange(n - q + 1)
            idx = set(range(a, a + q))
        elif o == 2:
            S, par = E.starts(seq)
            last = max(seq, key=lambda i: S[i] + E.lens[i])
            path = []
            x = last
            while x != -1:
                path.append(x)
                x = par[x]
            path.reverse()
            pos = {t: i for i, t in enumerate(seq)}
            gaps = sorted(((S[path[j + 1]] - S[path[j]], j) for j in range(len(path) - 1)), reverse=True)
            if gaps:
                j = gaps[min(len(gaps) - 1, int(rng.expovariate(1.0) * 1.5))][1]
                lo = max(0, j - q // 2)
                idx = set(pos[t] for t in path[lo:lo + q])
            else:
                idx = set(rng.sample(range(n), q))
        else:
            a = rng.randrange(n)
            win = list(range(max(0, a - 2 * q), min(n, a + 2 * q)))
            idx = set(rng.sample(win, min(q, len(win))))
        if o != 4:
            R = [seq[i] for i in idx]
            P = [seq[i] for i in range(n) if i not in idx]
            new = repair(P, R)
        c = f(new)
        if c <= cur or rng.random() < math.exp((cur - c) / temp):
            seq = new
            cur = c
            if int(c) < best:
                best = int(c)
                bseq = new[:]
                wts[o] += 0.5
                if log is not None:
                    log.append((round(el, 1), best, o))
    return bseq


def get_best_schedule(workload, num_seqs):
    """Order the transactions with an ALNS (destroy + best-insertion repair) on an exact fast cost model.

    Returns:
        Tuple of (makespan, schedule)
    """
    now = time.time()
    if _CLOCK["t0"] is None:
        _CLOCK["t0"] = now
    remaining = _TOTAL_BUDGET - (now - _CLOCK["t0"])
    E = _Engine(workload)
    nops = sum(len(t) for t in E.txs)
    # general rule: larger workloads (more key operations) get more time; stop early at the lower bound
    budget = max(1.0, min(remaining - 5.0, 80.0 + 0.19 * nops))
    lb = E.lower_bound()
    rng = random.Random()
    seq = _alns(E, budget, rng, lb)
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
