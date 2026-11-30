import random

from txn_simulator import Workload
from workloads import WORKLOAD_1, WORKLOAD_2, WORKLOAD_3

# EVOLVE-BLOCK-START

import math
import time

import numpy as np

_BIG = 1 << 20
_CLOCK = {"t0": None}
_ALNS_SHARE = 0.5
_TOTAL_BUDGET = 550.0      # seconds for all calls together (the task allows 600 per evaluation)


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

    def probe_insert(self, P, x):
        """For r = 0..len(P): makespan and sum of ends of P[:r] + [x] + P[r:] (numpy, all r at once)."""
        m = len(P)
        B = m + 1
        nk1 = self.nk + 1
        W = np.zeros((B, nk1), dtype=np.int64)
        A = np.zeros((B, nk1), dtype=np.int64)
        ms = np.zeros(B, dtype=np.int64)
        se = np.zeros(B, dtype=np.int64)
        K, CW, CR, UA, UW, Lm1 = self.K, self.CW, self.CR, self.UA, self.UW, self.Lm1
        Wb = np.zeros(nk1, dtype=np.int64)
        Ab = np.zeros(nk1, dtype=np.int64)
        msb = 0
        seb = 0
        Kx, CWx, CRx, UAx, UWx, Lx = K[x], CW[x], CR[x], UA[x], UW[x], int(Lm1[x])
        for t in range(m + 1):
            W[t] = Wb
            A[t] = Ab
            ms[t] = msb
            se[t] = seb
            if t > 0:
                tx = P[t - 1]
                Kt = K[tx]
                Wa = W[:t]
                Aa = A[:t]
                need = np.maximum(Aa[:, Kt] + CW[tx], Wa[:, Kt] + CR[tx]).max(1)
                s = np.maximum(need, 1)[:, None]
                Aa[:, Kt] = np.maximum(Aa[:, Kt], s + UA[tx])
                Wa[:, Kt] = np.maximum(Wa[:, Kt], s + UW[tx])
                e = s[:, 0] + Lm1[tx]
                np.maximum(ms[:t], e, out=ms[:t])
                se[:t] += e
            s = max(1, int(np.maximum(A[t, Kx] + CWx, W[t, Kx] + CRx).max()))
            A[t, Kx] = np.maximum(A[t, Kx], s + UAx)
            W[t, Kx] = np.maximum(W[t, Kx], s + UWx)
            if s + Lx > ms[t]:
                ms[t] = s + Lx
            se[t] += s + Lx
            if t < m:
                tx = P[t]
                Kt = K[tx]
                s = max(1, int(np.maximum(Ab[Kt] + CW[tx], Wb[Kt] + CR[tx]).max()))
                Ab[Kt] = np.maximum(Ab[Kt], s + UA[tx])
                Wb[Kt] = np.maximum(Wb[Kt], s + UW[tx])
                e = s + int(Lm1[tx])
                if e > msb:
                    msb = e
                seb += e
        return ms, se

    def probe_multi(self, P, X):
        """ms, se of shape (len(X), len(P)+1): X[a] inserted at position r of P (numpy, all at once)."""
        m = len(P)
        q = len(X)
        nk1 = self.nk + 1
        B = (m + 1) * q                      # row r * q + a; rows with r < t form a prefix block
        W = np.zeros((B, nk1), dtype=np.int64)
        A = np.zeros((B, nk1), dtype=np.int64)
        ms = np.zeros(B, dtype=np.int64)
        se = np.zeros(B, dtype=np.int64)
        K, CW, CR, UA, UW, Lm1 = self.K, self.CW, self.CR, self.UA, self.UW, self.Lm1
        Xa = np.asarray(X, dtype=np.int64)
        KX, CWX, CRX, UAX, UWX, LX = K[Xa], CW[Xa], CR[Xa], UA[Xa], UW[Xa], Lm1[Xa]
        qr = np.arange(q)[:, None]
        Wb = np.zeros(nk1, dtype=np.int64)
        Ab = np.zeros(nk1, dtype=np.int64)
        msb = 0
        seb = 0
        for t in range(m + 1):
            lo = t * q
            hi = lo + q
            W[lo:hi] = Wb
            A[lo:hi] = Ab
            ms[lo:hi] = msb
            se[lo:hi] = seb
            if t > 0:
                tx = P[t - 1]
                Kt = K[tx]
                Wa = W[:lo]
                Aa = A[:lo]
                need = np.maximum(Aa[:, Kt] + CW[tx], Wa[:, Kt] + CR[tx]).max(1)
                s = np.maximum(need, 1)[:, None]
                Aa[:, Kt] = np.maximum(Aa[:, Kt], s + UA[tx])
                Wa[:, Kt] = np.maximum(Wa[:, Kt], s + UW[tx])
                e = s[:, 0] + Lm1[tx]
                np.maximum(ms[:lo], e, out=ms[:lo])
                se[:lo] += e
            Ab_ = A[lo:hi]
            Wb_ = W[lo:hi]
            ga = Ab_[qr, KX]
            gw = Wb_[qr, KX]
            s = np.maximum(np.maximum(ga + CWX, gw + CRX).max(1), 1)[:, None]
            Ab_[qr, KX] = np.maximum(ga, s + UAX)
            Wb_[qr, KX] = np.maximum(gw, s + UWX)
            e = s[:, 0] + LX
            np.maximum(ms[lo:hi], e, out=ms[lo:hi])
            se[lo:hi] += e
            if t < m:
                tx = P[t]
                Kt = K[tx]
                s = max(1, int(np.maximum(Ab[Kt] + CW[tx], Wb[Kt] + CR[tx]).max()))
                Ab[Kt] = np.maximum(Ab[Kt], s + UA[tx])
                Wb[Kt] = np.maximum(Wb[Kt], s + UW[tx])
                e = s + int(Lm1[tx])
                if e > msb:
                    msb = e
                seb += e
        return ms.reshape(m + 1, q).T, se.reshape(m + 1, q).T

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


def _alns(E, budget, rng, lb, init=None, init2=False):
    """Adaptive large neighbourhood search: destroy 4-12% of the order (random, segment, around the largest
    start gap on the critical path, window), repair by regret-2 insertion (positions compared by makespan,
    then sum of end times), simulated-annealing acceptance on makespan + small sum-of-ends term."""
    n = E.n
    t0 = time.time()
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

    if init is not None and not init2:
        seq = list(init)
    else:
        order = list(range(n))
        rng.shuffle(order)
        seq = [order[0]]
        for x in order[1:]:
            seq = repair(seq, [x])
        if init is not None and f(list(init)) < f(seq):
            seq = list(init)
    cur = f(seq)
    best = int(cur)
    bseq = seq[:]
    T0, T1 = 1.5, 0.2
    wts = [1.0] * 4
    qlo, qhi = max(2, n // 25), max(3, n // 8)
    while best > lb:
        el = time.time() - t0
        if el > budget:
            break
        temp = T0 * (T1 / T0) ** (el / budget)
        q = min(n - 1, rng.randint(qlo, qhi))
        o = rng.choices(range(4), weights=wts)[0]
        if o == 0:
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
    return bseq


def _layer_orders(txns, nk, cost, rng, restarts, deadline):
    """Construction keyed on the keys of the first and last keyed operation of every transaction (it is applied to
    every workload; it suits transactions that read a key first and write a key last, but does not check that): rank
    the keys; transactions whose first key ranks below their last key go first (sorted so that, for such
    transactions, readers of a key come before its writers), the rest after; the key ranking is improved by swap
    hill-climbing. Returns (cost, order) of the best order found, or None only if a transaction has no keyed op."""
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


def _layer_init(workload, E, rng, deadline):
    """Key-rank layer construction of pool PR P0001 (_layer_orders, copied unchanged), used as a start."""
    kid = {}
    txns = []
    for ops in workload.txns:
        rd, wr = [], []
        L = ops[0][3] if ops else 1
        for (o, k, p, l) in ops:
            ki = kid.setdefault(k, len(kid))
            (wr if o == "w" else rd).append((ki, p - 1))
        txns.append((tuple(rd), tuple(wr), L))
    return _layer_orders(txns, len(kid), lambda q: E.cost2(q)[0], rng, 200, deadline)


def _pair_deltas(workload):
    """D[i, j] = least s_j - s_i when i precedes j and they conflict (max over conflicting op pairs of
    p_i - p_j + 1); C[i, j] = whether they conflict.  Under an order, s_j = max(1, max over earlier conflicting i
    of s_i + D[i, j]), so a vector of starts is reproduced by an order iff every conflicting pair is oriented one
    way or the other with its separation."""
    n = workload.num_txns
    per = {}
    for i, txn in enumerate(workload.txns):
        for (t, k, p, _) in txn:
            per.setdefault(k, []).append((i, p, t == "w"))
    D = np.full((n, n), -_BIG, dtype=np.int64)
    for ops in per.values():
        if not any(w for _, _, w in ops):
            continue
        for (i, p, w) in ops:
            for (j, q, v) in ops:
                if i != j and (w or v) and p - q + 1 > D[i, j]:
                    D[i, j] = p - q + 1
    C = D > -_BIG
    return np.where(C, D, 0), C


def _order_from_starts(s, D, C):
    """An order whose list schedule starts every txn no later than s, if the pair constraints hold."""
    n = len(s)
    s = [int(x) for x in s]
    indeg = [0] * n
    succ = [[] for _ in range(n)]
    for a in range(n):
        for b in range(a + 1, n):
            if not C[a, b]:
                continue
            ab = s[b] - s[a] >= D[a, b]
            ba = s[a] - s[b] >= D[b, a]
            if ab == ba:
                e = (a, b) if (s[a], a) < (s[b], b) else (b, a)
            elif ab:
                e = (a, b)
            else:
                e = (b, a)
            succ[e[0]].append(e[1])
            indeg[e[1]] += 1
    import heapq
    h = [(s[i], i) for i in range(n) if indeg[i] == 0]
    heapq.heapify(h)
    out = []
    while h:
        _, i = heapq.heappop(h)
        out.append(i)
        for j in succ[i]:
            indeg[j] -= 1
            if indeg[j] == 0:
                heapq.heappush(h, (s[j], j))
    if len(out) < n:
        seen = set(out)
        out += sorted((i for i in range(n) if i not in seen), key=lambda i: s[i])
    return out


class _TimeTabu:
    """Tabu search on start times for a fixed makespan M (penalty = number of conflicting pairs whose starts are
    too close for either orientation); after each success M is lowered by deleting the time slot whose removal
    breaks the fewest pairs."""

    def __init__(self, D, C, lens, rng, M0):
        self.D, self.C, self.rng = D, C, rng
        self.L = np.array(lens, dtype=np.int64)
        self.n = n = len(lens)
        # tmpl[j][i, u + V0] = 1 iff starts with s_i - s_j = u violate pair (i, j): -D[i, j] < u < D[j, i]
        self.V0 = V0 = int(M0 - self.L.min() + 1)
        u = np.arange(-V0, V0 + 1)[None, :]
        self.tmpl = [((u > -D[:, j][:, None]) & (u < D[j, :][:, None]) & C[:, j][:, None]).astype(np.int32)
                     for j in range(n)]

    def setup(self, M, s):
        self.M = M
        self.smax = M - self.L + 1
        self.V = V = int(self.smax.max())
        self.vals = np.arange(1, V + 1)
        self.s = np.clip(np.array(s, dtype=np.int64), 1, self.smax)
        self.big = (self.vals[None, :] > self.smax[:, None]).astype(np.int64) * (1 << 40)
        P = np.zeros((self.n, V), dtype=np.int32)
        for j in range(self.n):
            P += self.bad(j, self.s[j])
        self.P = P

    def bad(self, j, sj):
        a = self.V0 + 1 - int(sj)
        return self.tmpl[j][:, a:a + self.V]

    def npairs(self, s):
        d = s[None, :] - s[:, None]
        ok = (d >= self.D) | (-d >= self.D.T)
        return int((self.C & ~ok).sum()) // 2

    def compress(self, s):
        """Delete the time slot t (starts > t move one earlier) that leaves the fewest violated pairs."""
        best = None
        for t in range(0, int(s.max()) + 1):
            s2 = s - (s > t)
            c = self.npairs(s2)
            if best is None or c < best[0]:
                best = (c, t)
        return s - (s > best[1])

    def run(self, t_end):
        n, rng = self.n, self.rng
        tabu = np.zeros((n, self.V), dtype=np.int64)
        ar = np.arange(n)
        it = 0
        while True:
            c = self.P[ar, self.s - 1]
            confl = np.flatnonzero(c > 0)
            if len(confl) == 0:
                return True
            it += 1
            if (it & 31) == 0 and time.time() > t_end:
                return False
            sub = self.P[confl] + self.big[confl] - c[confl][:, None]
            cand = np.where(tabu[confl] > it, 1 << 50, sub)
            cand[np.arange(len(confl)), self.s[confl] - 1] = 1 << 50
            m = cand.min()
            idx = np.argwhere(cand == m)
            a, b = idx[rng.randrange(len(idx))]
            i = confl[a]
            tabu[i, self.s[i] - 1] = it + 10 + rng.randrange(10) + int(0.6 * len(confl))
            self.P -= self.bad(i, self.s[i])
            self.s[i] = b + 1
            self.P += self.bad(i, b + 1)


def _tabu_squeeze(E, workload, seq, t_end, rng):
    """Lower the makespan of seq by time-space tabu search; every result is re-costed exactly.
    Returns (best order, whether the model reproduced its schedules)."""
    D, C = _pair_deltas(workload)
    best_seq = list(seq)
    best = E.cost2(best_seq)[0]
    S, _ = E.starts(best_seq)
    s = np.array([S[i] for i in range(E.n)], dtype=np.int64)
    tt = _TimeTabu(D, C, E.lens, rng, best)
    while time.time() < t_end:
        M = best - 1
        tt.setup(M, s)
        tt.s = np.clip(tt.compress(np.array(s)), 1, tt.smax)
        tt.setup(M, tt.s)
        if not tt.run(t_end):
            break
        order = _order_from_starts(tt.s, D, C)
        real = E.cost2(order)[0]
        if real > M:
            return best_seq, False
        best, best_seq = real, order
        S, _ = E.starts(order)
        s = np.array([S[i] for i in range(E.n)], dtype=np.int64)
    return best_seq, True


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
    budget = max(1.0, min(remaining - 5.0, 100.0 + 0.18 * nops))
    lb = E.lower_bound()
    rng = random.Random()
    t_end = time.time() + budget
    init = None
    lay = _layer_init(workload, E, rng, time.time() + 0.05 * budget)
    if lay is not None and lay[1] is not None:
        init = lay[1]
    seq = _alns(E, (t_end - time.time()) * _ALNS_SHARE, rng, lb, init=init, init2=True)
    if E.cost2(seq)[0] > lb and time.time() < t_end:
        seq, exact = _tabu_squeeze(E, workload, seq, t_end, rng)
        if not exact and time.time() < t_end - 1.0:
            seq = _alns(E, t_end - time.time(), rng, lb, init=seq)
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
