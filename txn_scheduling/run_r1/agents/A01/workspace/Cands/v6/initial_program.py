import random

from txn_simulator import Workload
from workloads import WORKLOAD_1, WORKLOAD_2, WORKLOAD_3

# EVOLVE-BLOCK-START

import math
import random
import time

import numpy as np

_BIG = 1 << 20
_NEG = -(1 << 40)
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
        self.Lm1 = np.array(lens, dtype=np.int64) - 1
        self.D = self._lag_matrix()

    def _lag_matrix(self):
        """D[i, j] = least start offset of j after i when i precedes j and they conflict (_NEG otherwise).

        The simulator's start times are longest paths: s_j = max(1, max over earlier i of s_i + D[i, j])."""
        n = self.n
        D = np.full((n, n), _NEG, dtype=np.int64)
        by_key = {}
        for i, t in enumerate(self.txs):
            for (k, pw, pr, ua, uw) in t:
                by_key.setdefault(k, []).append((i, pw, pr, ua, uw))
        for lst in by_key.values():
            if len(lst) < 2:
                continue
            a = np.array(lst, dtype=np.int64)
            idx, pw, pr, ua, uw = a[:, 0], a[:, 1], a[:, 2], a[:, 3], a[:, 4]
            hasw = pw < _BIG
            first = np.minimum(pw, pr)
            # i writes: its last write before j's first op; j writes: i's last op before j's first write
            l1 = np.where(hasw[:, None], uw[:, None] - first[None, :] + 1, _NEG)
            l2 = np.where(hasw[None, :], ua[:, None] - pw[None, :] + 1, _NEG)
            ix = np.ix_(idx, idx)
            D[ix] = np.maximum(D[ix], np.maximum(l1, l2))
        np.fill_diagonal(D, _NEG)
        return D

    def heads(self, order):
        """Start times of the order (numpy int array) and its makespan."""
        m = len(order)
        Ds = self.D[np.ix_(order, order)]
        s = np.ones(m, dtype=np.int64)
        for t in range(1, m):
            v = (s[:t] + Ds[:t, t]).max()
            if v > 1:
                s[t] = v
        return s, (int((s + self.Lm1[order]).max()) if m else 0)

    def heads_tails(self, order):
        """Start times, tails (longest path from a txn's start to the end) and makespan of the order."""
        m = len(order)
        Ds = self.D[np.ix_(order, order)]
        s = np.ones(m, dtype=np.int64)
        for t in range(1, m):
            v = (s[:t] + Ds[:t, t]).max()
            if v > 1:
                s[t] = v
        tl = self.Lm1[order].copy()
        for t in range(m - 2, -1, -1):
            v = (Ds[t, t + 1:] + tl[t + 1:]).max()
            if v > tl[t]:
                tl[t] = v
        return s, tl, (int((s + self.Lm1[order]).max()) if m else 0)

    def heads_tails_after_insert(self, order, s0, tl0, r):
        """heads_tails of order, where order[r] was just inserted into an order with heads s0 / tails tl0:
        heads before r and tails after r are unchanged."""
        m = len(order)
        Ds = self.D[np.ix_(order, order)]
        s = np.empty(m, dtype=np.int64)
        s[:r] = s0[:r]
        for t in range(r, m):
            v = (s[:t] + Ds[:t, t]).max() if t else 1
            s[t] = v if v > 1 else 1
        Lm = self.Lm1[order]
        tl = np.empty(m, dtype=np.int64)
        tl[r + 1:] = tl0[r:]
        for t in range(r, -1, -1):
            v = (Ds[t, t + 1:] + tl[t + 1:]).max() if t < m - 1 else Lm[t]
            tl[t] = v if v > Lm[t] else Lm[t]
        return s, tl, int((s + Lm).max())

    def end_sums(self, P, x, cands):
        """Sum of end times of P[:r] + [x] + P[r:] for each r in cands (numpy, all at once)."""
        orders = np.array([P[:r] + [x] + P[r:] for r in cands], dtype=np.int64)
        K, m = orders.shape
        Ds = self.D[orders[:, :, None], orders[:, None, :]]
        s = np.ones((K, m), dtype=np.int64)
        for t in range(1, m):
            s[:, t] = np.maximum((s[:, :t] + Ds[:, :t, t]).max(1), 1)
        return (s + self.Lm1[orders]).sum(1)

    def _entry_exit(self, order, s, tl, X):
        """For each x in X and position p of the order: head of x if inserted at p (H) and its tail (T)."""
        q = len(X)
        m = len(order)
        H = np.ones((q, m + 1), dtype=np.int64)
        T = np.empty((q, m + 1), dtype=np.int64)
        LX = self.Lm1[X]
        T[:, m] = LX
        if m:
            A = s[None, :] + self.D[np.ix_(order, X)].T
            H[:, 1:] = np.maximum(np.maximum.accumulate(A, axis=1), 1)
            Bm = self.D[np.ix_(X, order)] + tl[None, :]
            T[:, :m] = np.maximum(np.maximum.accumulate(Bm[:, ::-1], axis=1)[:, ::-1], LX[:, None])
        return H, T

    def probe(self, order, s, tl, ms, X):
        """Makespan (q, m+1) of inserting X[a] at position p, and the longest path through X[a].

        Paths avoiding x keep their length (relative order unchanged); the longest path through x is
        head(x) + tail(x), both prefix/suffix maxima over the order."""
        H, T = self._entry_exit(order, s, tl, np.asarray(X, dtype=np.int64))
        through = H + T
        return np.maximum(through, ms), through

    def best_window(self, seq, a, w, rng):
        """Exact best order of the window seq[a:a+w] with the rest fixed: every permutation at once.

        Heads from the prefix and tails into the suffix are fixed; inside the window heads and tails are
        longest paths; the makespan is max(paths avoiding the window, max over window txns of head + tail).
        Ties: smaller sum of window heads, then random. Returns the new window order (a list)."""
        import itertools
        n = len(seq)
        W = seq[a:a + w]
        P = seq[:a] + seq[a + w:]
        po = np.asarray(P, dtype=np.int64)
        s, tl, ms = self.heads_tails(po)
        Wa = np.asarray(W, dtype=np.int64)
        H, T = self._entry_exit(po, s, tl, Wa)
        h0 = H[:, a]
        t0 = T[:, a]
        perms = self._perms(w)
        Dw = self.D[np.ix_(Wa, Wa)]
        k = perms.shape[0]
        S = np.empty((k, w), dtype=np.int64)
        Tl = np.empty((k, w), dtype=np.int64)
        for i in range(w):
            v = h0[perms[:, i]]
            for j in range(i):
                v = np.maximum(v, S[:, j] + Dw[perms[:, j], perms[:, i]])
            S[:, i] = v
        for i in range(w - 1, -1, -1):
            v = t0[perms[:, i]]
            for j in range(i + 1, w):
                v = np.maximum(v, Tl[:, j] + Dw[perms[:, i], perms[:, j]])
            Tl[:, i] = v
        cost = np.maximum((S + Tl).max(1), ms)
        key = cost * (w * (int(S.max()) + 1) + 1) + S.sum(1)
        cand = np.flatnonzero(key == key.min())
        c = int(cand[rng.randrange(len(cand))])
        return [W[i] for i in perms[c]]

    def _perms(self, w):
        cache = self.__dict__.setdefault("_perm_cache", {})
        if w not in cache:
            import itertools
            cache[w] = np.array(list(itertools.permutations(range(w))), dtype=np.int64)
        return cache[w]

    def probe_block(self, order, s, tl, ms, B):
        """Makespan (m+1,) of inserting the block B (kept in its order) at position p, and the longest path
        through the block."""
        B = np.asarray(B, dtype=np.int64)
        k = len(B)
        H, T = self._entry_exit(order, s, tl, B)
        D = self.D
        S = [None] * k
        for i in range(k):
            v = H[i]
            for j in range(i):
                v = np.maximum(v, S[j] + D[B[j], B[i]])
            S[i] = v
        Tl = [None] * k
        for i in range(k - 1, -1, -1):
            v = T[i]
            for j in range(i + 1, k):
                v = np.maximum(v, Tl[j] + D[B[i], B[j]])
            Tl[i] = v
        through = S[0] + Tl[0]
        for i in range(1, k):
            through = np.maximum(through, S[i] + Tl[i])
        return np.maximum(through, ms), through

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


def _alns(E, budget, rng, lb, clock=time.time, qlo=None, qhi=None, log=None, tiek=0, T0=1.5, T1=0.2, wmax=7, regret=True, sef=1.0, ops=None):
    """Adaptive large neighbourhood search on the order.

    Destroy (random, a segment, around the largest start gap on the critical path, a window) and repair by
    regret-2 insertion, or relocate a block of consecutive txns as a unit; every insertion position is
    evaluated exactly by head/tail longest paths. Ties: makespan, then the longest path through the
    inserted txn, then (for up to tiek tied positions) the sum of end times. Acceptance: simulated annealing
    on makespan + (sum of end times) / (n * makespan + 1)."""
    n = E.n
    t0 = clock()
    if n <= 1:
        return list(range(n))
    Lm1 = E.Lm1

    def f(sq):
        o = np.asarray(sq, dtype=np.int64)
        s, m_ = E.heads(o)
        return m_ + sef * int((s + Lm1[o]).sum()) / (n * m_ + 1.0)

    def place(P, x, cands):
        """Pick among tied insertion positions by sum of end times (up to tiek of them), then randomly."""
        if len(cands) > 1 and tiek > 0:
            if len(cands) > tiek:
                cands = [cands[i] for i in rng.sample(range(len(cands)), tiek)]
            v = E.end_sums(P, x, cands)
            cands = [r for r, e in zip(cands, v) if e == v.min()]
        return cands[rng.randrange(len(cands))]

    def repair(P, R):
        """Regret-2 insertion: insert the txn whose best and second-best positions differ most."""
        R = R[:]
        o = np.asarray(P, dtype=np.int64)
        s, tl, ms = E.heads_tails(o)
        while R:
            cost, through = E.probe(o, s, tl, ms, R)
            key = cost * (4 * int(through.max()) + 4) + through
            bestk = key.min(1)
            if len(R) > 1 and regret:
                srt = np.sort(cost, axis=1)
                reg = srt[:, 1] - srt[:, 0]
                cand = np.flatnonzero(reg == reg.max())
            elif len(R) > 1:
                cand = np.arange(len(R))
            else:
                cand = np.arange(1)
            if not regret:
                cand = np.array([rng.randrange(len(R))])
            mk = bestk[cand].min()
            cand = cand[bestk[cand] == mk]
            a = int(cand[rng.randrange(len(cand))])
            x = R.pop(a)
            r = place(P, x, [int(r) for r in np.flatnonzero(key[a] == mk)])
            P.insert(r, x)
            if R:
                o = np.asarray(P, dtype=np.int64)
                s, tl, ms = E.heads_tails_after_insert(o, s, tl, r)
        return P

    order = list(range(n))
    rng.shuffle(order)
    seq = repair([order[0]], order[1:])
    cur = f(seq)
    best = int(cur)
    bseq = seq[:]
    wts = [1.0] * 6 if ops is None else [float(x) for x in ops]
    qlo = qlo or max(2, n // 25)
    qhi = qhi or max(3, n // 8)
    while best > lb:
        el = clock() - t0
        if el > budget:
            break
        temp = T0 * (T1 / T0) ** (el / budget)
        q = min(n - 1, rng.randint(qlo, qhi))
        o = rng.choices(range(6), weights=wts)[0]
        idx = None
        if o == 5:
            # exact best permutation of a window of consecutive txns
            w = min(n, wmax)
            a = rng.randrange(n - w + 1)
            new = seq[:a] + E.best_window(seq, a, w, rng) + seq[a + w:]
        elif o == 4:
            # relocate a block of 2..q consecutive txns, kept in order, to its best position
            bl = min(n - 1, rng.randint(2, max(2, q)))
            a = rng.randrange(n - bl + 1)
            seg = seq[a:a + bl]
            P = seq[:a] + seq[a + bl:]
            po = np.asarray(P, dtype=np.int64)
            s, tl, ms = E.heads_tails(po)
            cost, through = E.probe_block(po, s, tl, ms, seg)
            key = cost * (4 * int(through.max()) + 4) + through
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
            so = np.asarray(seq, dtype=np.int64)
            s, ms = E.heads(so)
            t = int(np.argmax(s + Lm1[so]))
            path = [t]
            gaps = []
            while s[t] > 1:
                prev = np.flatnonzero(s[:t] + E.D[so[:t], so[t]] == s[t])
                if len(prev) == 0:
                    break
                u = int(prev[-1])
                gaps.append((int(s[t] - s[u]), len(path)))
                path.append(u)
                t = u
            path.reverse()
            if gaps:
                gaps.sort(reverse=True)
                g = gaps[min(len(gaps) - 1, int(rng.expovariate(1.0) * 1.5))][1]
                j = len(path) - 1 - g
                lo = max(0, j - q // 2)
                idx = set(path[lo:lo + q])
            else:
                idx = set(rng.sample(range(n), q))
        else:
            a = rng.randrange(n)
            win = list(range(max(0, a - 2 * q), min(n, a + 2 * q)))
            idx = set(rng.sample(win, min(q, len(win))))
        if idx is not None:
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
    """Order the transactions with an ALNS (destroy + exact best-insertion repair by longest paths).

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
