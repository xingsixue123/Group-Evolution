import sys, random, math, time
import numpy as np
sys.path.insert(0,'/workspace/Scratch/r1'); sys.path.insert(0,'/app')
from eng import prep, cost
from blk import dmatrix, block_insert_all, NEGB

class State:
    def __init__(self, T, lens, K, seq):
        self.T, self.lens, self.K = T, lens, K
        n = len(seq); self.n = n
        self.seq = list(seq)
        self.FA = [None] * (n + 1); self.FW = [None] * (n + 1); self.s = [0] * n
        self.GA = [None] * (n + 1); self.GW = [None] * (n + 1); self.t = [0] * n
        self.fwd(0); self.bwd(n - 1)
    def fwd(self, lo):
        T, K, seq = self.T, self.K, self.seq
        if lo == 0: A = [-1] * K; Wt = [-1] * K
        else: A = self.FA[lo][:]; Wt = self.FW[lo][:]
        FA, FW, S = self.FA, self.FW, self.s
        for i in range(lo, self.n):
            FA[i] = A[:]; FW[i] = Wt[:]
            ops = T[seq[i]]; s = 0
            for k, p, w in ops:
                b = (A[k] if w else Wt[k]) + 1 - p
                if b > s: s = b
            for k, p, w in ops:
                x = s + p
                if x > A[k]: A[k] = x
                if w and x > Wt[k]: Wt[k] = x
            S[i] = s
        FA[self.n] = A; FW[self.n] = Wt
    def bwd(self, hi):
        T, K, seq, lens = self.T, self.K, self.seq, self.lens
        n = self.n
        if hi == n - 1: RA = [NEGB] * K; RW = [NEGB] * K
        else: RA = self.GA[hi + 1][:]; RW = self.GW[hi + 1][:]
        GA, GW, Q = self.GA, self.GW, self.t
        GA[n] = [NEGB] * K if hi == n - 1 else GA[n]; GW[n] = [NEGB] * K if hi == n - 1 else GW[n]
        for idx in range(hi, -1, -1):
            t = seq[idx]; ops = T[t]; q = lens[t]
            for k, p, w in ops:
                c = p + 1 + (RA[k] if w else RW[k])
                if c > q: q = c
            for k, p, w in ops:
                v = q - p
                if v > RA[k]: RA[k] = v
                if w and v > RW[k]: RW[k] = v
            Q[idx] = q
            GA[idx] = RA[:]; GW[idx] = RW[:]
    def removed(self, a, l):
        """heads and tails of the order without seq[a:a+l]"""
        T, lens, seq = self.T, self.lens, self.seq
        n = self.n
        s = self.s[:a]
        A = self.FA[a][:]; Wt = self.FW[a][:]
        for i in range(a + l, n):
            ops = T[seq[i]]; x0 = 0
            for k, p, w in ops:
                b = (A[k] if w else Wt[k]) + 1 - p
                if b > x0: x0 = b
            for k, p, w in ops:
                x = x0 + p
                if x > A[k]: A[k] = x
                if w and x > Wt[k]: Wt[k] = x
            s.append(x0)
        tl = [0] * a
        RA = self.GA[a + l][:]; RW = self.GW[a + l][:]
        for idx in range(a - 1, -1, -1):
            t = seq[idx]; ops = T[t]; q = lens[t]
            for k, p, w in ops:
                c = p + 1 + (RA[k] if w else RW[k])
                if c > q: q = c
            for k, p, w in ops:
                v = q - p
                if v > RA[k]: RA[k] = v
                if w and v > RW[k]: RW[k] = v
            tl[idx] = q
        return s, tl + self.t[a + l:]
    def apply(self, newseq, lo, hi):
        self.seq = newseq
        self.fwd(lo); self.bwd(hi)
    def makespan(self):
        return max(a + b for a, b in zip(self.s, self.t))

def search(T, lens, K, D, init, deadline, rng, temp0=1.0, temp1=0.1, lmax=8, mean_l=2.0, stats=None):
    n = len(init); la = np.asarray(lens, dtype=np.int64)
    S = State(T, lens, K, init); cur = S.makespan(); best = cur; bseq = S.seq[:]
    start = time.time(); span = deadline - start; it = 0; acc = 0
    while True:
        if (it & 15) == 0:
            now = time.time()
            if now >= deadline: break
            temp = temp0 * (temp1 / temp0) ** ((now - start) / span)
        it += 1
        l = min(lmax, n - 1, 1 + int(rng.expovariate(1.0 / mean_l)))
        a = rng.randrange(n - l + 1)
        seq = S.seq
        B = seq[a:a + l]; R = seq[:a] + seq[a + l:]
        s, t = S.removed(a, l)
        vals, thr = block_insert_all(D, la, R, s, t, B)
        key = vals * 4096 + thr
        key[a] = 1 << 60
        mn = key.min(); c = np.flatnonzero(key == mn); p = int(c[rng.randrange(len(c))])
        newc = int(vals[p])
        if newc <= cur or rng.random() < math.exp((cur - newc) / temp):
            acc += 1
            ns = R[:p] + B + R[p:]
            lo = min(a, p); hi = max(a, p) + l - 1
            S.apply(ns, lo, hi); cur = newc
            if cur < best: best = cur; bseq = ns[:]
    if stats is not None: stats['it'] = it; stats['acc'] = acc
    return best, bseq

if __name__ == '__main__':
    import workloads, json
    from txn_simulator import Workload
    name = sys.argv[1]; secs = float(sys.argv[2]); seed = int(sys.argv[3]); lmax = int(sys.argv[4])
    t0 = float(sys.argv[5]) if len(sys.argv) > 5 else 1.0
    t1 = float(sys.argv[6]) if len(sys.argv) > 6 else 0.1
    w = Workload(getattr(workloads, name)); T, L, K = prep(w); n = len(T)
    D = dmatrix(T, n); rng = random.Random(seed)
    init = list(range(n)); rng.shuffle(init)
    # self-check State.removed against full recompute
    from blk import heads, tails
    St = State(T, L, K, init)
    for trial in range(30):
        l = rng.randint(1, 6); a = rng.randrange(n - l + 1)
        s, t = St.removed(a, l); R = St.seq[:a] + St.seq[a+l:]
        assert s == heads(T, K, R) and t == tails(T, L, K, R)
        p = rng.randrange(len(R)+1); ns = R[:p] + St.seq[a:a+l] + R[p:]
        St.apply(ns, min(a,p), max(a,p)+l-1)
        assert St.s == heads(T, K, ns) and St.t == tails(T, L, K, ns), trial
        assert St.makespan() == w.get_opt_seq_cost(ns)
    st = {}
    b, s = search(T, L, K, D, init, time.time() + secs, rng, temp0=t0, temp1=t1, lmax=lmax, stats=st)
    print(name, 'lmax', lmax, 't0', t0, 't1', t1, 'seed', seed, 'best', b, 'check', w.get_opt_seq_cost(s), 'iters', st['it'], 'acc', st['acc'], flush=True)
    json.dump(s, open(f'/workspace/Scratch/r1/logs/blk2_{name}_{seed}_{b}.json', 'w'))
