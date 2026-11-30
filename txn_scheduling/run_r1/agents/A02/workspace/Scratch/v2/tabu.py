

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

    def __init__(self, D, C, lens, rng):
        self.D, self.C, self.rng = D, C, rng
        self.L = np.array(lens, dtype=np.int64)
        self.n = len(lens)

    def setup(self, M, s):
        self.M = M
        self.smax = M - self.L + 1
        self.V = V = int(self.smax.max())
        self.vals = np.arange(1, V + 1)
        self.s = np.clip(np.array(s, dtype=np.int64), 1, self.smax)
        self.big = (self.vals[None, :] > self.smax[:, None]) * (1 << 40)
        P = np.zeros((self.n, V), dtype=np.int64)
        for j in range(self.n):
            P += self.bad(j, self.s[j])
        self.P = P

    def bad(self, j, sj):
        lo = sj - self.D[:, j]
        hi = sj + self.D[j, :]
        v = self.vals[None, :]
        return (v > lo[:, None]) & (v < hi[:, None]) & self.C[:, j][:, None]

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
    tt = _TimeTabu(D, C, E.lens, rng)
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
