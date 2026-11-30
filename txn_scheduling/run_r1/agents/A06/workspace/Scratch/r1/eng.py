import sys, random, math, time
sys.path.insert(0,'/app')

def prep(workload):
    kid = {}
    T = []
    lens = []
    for ops in workload.txns:
        L = ops[0][3] if ops else 0
        lst = []
        for (ty, key, pos, _) in ops:
            if key not in kid: kid[key] = len(kid)
            lst.append((kid[key], pos - 1, ty == 'w'))
        T.append(tuple(lst)); lens.append(L)
    return T, lens, len(kid)

def cost(T, lens, K, seq):
    A = [-1] * K; Wt = [-1] * K; M = 0
    for t in seq:
        ops = T[t]; s = 0
        for k, p, w in ops:
            b = (A[k] if w else Wt[k]) + 1 - p
            if b > s: s = b
        for k, p, w in ops:
            x = s + p
            if x > A[k]: A[k] = x
            if w and x > Wt[k]: Wt[k] = x
        e = s + lens[t]
        if e > M: M = e
    return M

class Seq:
    """order + prefix snapshots for fast re-evaluation from a position"""
    def __init__(self, T, lens, K, seq):
        self.T, self.lens, self.K = T, lens, K
        self.set(seq)
    def set(self, seq, lo=0):
        T, lens = self.T, self.lens
        n = len(seq)
        if lo == 0:
            self.seq = list(seq)
            self.SA = [None] * (n + 1); self.SW = [None] * (n + 1); self.SM = [0] * (n + 1)
            A = [-1] * self.K; Wt = [-1] * self.K; M = 0
        else:
            self.seq[lo:] = seq[lo:]
            A = self.SA[lo][:]; Wt = self.SW[lo][:]; M = self.SM[lo]
        SA, SW, SM = self.SA, self.SW, self.SM
        for i in range(lo, n):
            SA[i] = A[:]; SW[i] = Wt[:]; SM[i] = M
            t = seq[i]; ops = T[t]; s = 0
            for k, p, w in ops:
                b = (A[k] if w else Wt[k]) + 1 - p
                if b > s: s = b
            for k, p, w in ops:
                x = s + p
                if x > A[k]: A[k] = x
                if w and x > Wt[k]: Wt[k] = x
            e = s + lens[t]
            if e > M: M = e
        SA[n] = A; SW[n] = Wt; SM[n] = M
        self.M = M
        return M
    def eval_from(self, seq, lo, bound=1 << 30):
        """makespan of seq which equals self.seq on [0,lo); stops early when >= bound"""
        T, lens = self.T, self.lens
        A = self.SA[lo][:]; Wt = self.SW[lo][:]; M = self.SM[lo]
        for i in range(lo, len(seq)):
            t = seq[i]; ops = T[t]; s = 0
            for k, p, w in ops:
                b = (A[k] if w else Wt[k]) + 1 - p
                if b > s: s = b
            for k, p, w in ops:
                x = s + p
                if x > A[k]: A[k] = x
                if w and x > Wt[k]: Wt[k] = x
            e = s + lens[t]
            if e > M:
                M = e
                if M >= bound: return M
        return M

def sa(T, lens, K, init, iters, t0=2.0, t1=0.05, rng=random):
    n = len(init)
    S = Seq(T, lens, K, init)
    cur = S.M; best = cur; bseq = S.seq[:]
    for it in range(iters):
        temp = t0 * (t1 / t0) ** (it / iters)
        seq = S.seq[:]
        r = rng.random()
        if r < 0.6:
            i = rng.randrange(n); j = rng.randrange(n)
            if i == j: continue
            x = seq.pop(i); seq.insert(j, x); lo = min(i, j)
        elif r < 0.8:
            i = rng.randrange(n); j = rng.randrange(n)
            if i == j: continue
            seq[i], seq[j] = seq[j], seq[i]; lo = min(i, j)
        else:
            L = rng.randint(2, 6); i = rng.randrange(n - L + 1)
            blk = seq[i:i + L]; del seq[i:i + L]
            j = rng.randrange(len(seq) + 1); seq[j:j] = blk; lo = min(i, j)
        # accept threshold: cur - temp*ln(u)
        thr = cur - temp * math.log(rng.random() + 1e-300)
        c = S.eval_from(seq, lo, int(thr) + 1)
        if c <= thr:
            S.set(seq, lo); cur = S.M
            if cur < best: best = cur; bseq = S.seq[:]
    return best, bseq
