import math, random, time

class SeqState:
    """Sequence with per-position snapshots of per-key state for fast suffix re-evaluation."""
    def __init__(self, ops, L, K, lam):
        self.ops, self.L, self.K, self.lam = ops, L, K, lam
        self.NEG = -10**9

    def run(self, seq, p0, snap, thr=None, store=None):
        """Evaluate seq from position p0 using snapshot snap=(mw, ma, M, S). Returns f or None if f > thr."""
        mw, ma, M, S = snap
        mw = mw[:]; ma = ma[:]
        ops, L, lam = self.ops, self.L, self.lam
        for idx in range(p0, len(seq)):
            if store is not None and (idx & 7) == 0: store[idx >> 3] = (mw[:], ma[:], M, S)
            j = seq[idx]
            s = 1
            oj = ops[j]
            for (k, w, o) in oj:
                v = (ma[k] if w else mw[k]) + 1 - o
                if v > s: s = v
            for (k, w, o) in oj:
                t = s + o
                if t > ma[k]: ma[k] = t
                if w and t > mw[k]: mw[k] = t
            e = s + L[j] - 1
            if e > M: M = e
            S += s
            if thr is not None and M + lam * S > thr: return None
        return M + lam * S, M

def anneal(P, seq, T_sec, rng, lam=0.002, temp0=2.0, temp1=0.2, deadline=None):
    n = len(seq)
    st = SeqState(P.ops, P.L, P.K, lam)
    NEG = st.NEG
    snap0 = ([NEG] * P.K, [NEG] * P.K, 0, 0)
    store = [None] * (n // 8 + 1)
    f, M = st.run(seq, 0, snap0, store=store)
    best = (M, f, seq[:])
    t0 = time.time(); it = 0; acc = 0
    end = t0 + T_sec
    temp = temp0
    while True:
        it += 1
        if (it & 255) == 0:
            now = time.time()
            if now >= end: break
            frac = (now - t0) / T_sec
            temp = temp0 * (temp1 / temp0) ** frac
        r = rng.random()
        if r < 0.5:
            i = rng.randrange(n)
            d = int(rng.expovariate(1 / 6.0)) + 1
            j = i + d if rng.random() < 0.5 else i - d
            if j < 0 or j >= n: continue
            q = seq[:]; x = q.pop(i); q.insert(j, x); p0 = min(i, j)
        elif r < 0.8:
            i = rng.randrange(n); d = int(rng.expovariate(1 / 6.0)) + 1; j = i + d
            if j >= n: continue
            q = seq[:]; q[i], q[j] = q[j], q[i]; p0 = i
        else:
            k = rng.randint(2, 6); i = rng.randrange(n - k)
            seg = seq[i:i + k]; q = seq[:i] + seq[i + k:]
            d = int(rng.expovariate(1 / 8.0)) + 1
            j = i + d if rng.random() < 0.5 else i - d
            if j < 0 or j > len(q): continue
            q[j:j] = seg; p0 = min(i, j)
        thr = f - temp * math.log(1.0 - rng.random() + 1e-300)
        p0 &= ~7
        res = st.run(q, p0, store[p0 >> 3], thr=thr)
        if res is None: continue
        acc += 1
        seq = q
        f, M = st.run(seq, p0, store[p0 >> 3], store=store)
        if M < best[0] or (M == best[0] and f < best[1]):
            best = (M, f, seq[:])
    return best, it, acc
