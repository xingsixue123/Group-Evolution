import sys, random, math, time
import numpy as np
sys.path.insert(0,'/workspace/Scratch/r1'); sys.path.insert(0,'/app')
from eng import prep, cost
NEGB = -(1 << 40)

def dmatrix(T, n):
    D = np.full((n, n), NEGB, dtype=np.int64)
    byk = {}
    for i, ops in enumerate(T):
        for k, p, w in ops:
            byk.setdefault(k, []).append((i, p, w))
    for lst in byk.values():
        for (u, pu, wu) in lst:
            for (v, pv, wv) in lst:
                if u != v and (wu or wv) and pu - pv + 1 > D[u, v]:
                    D[u, v] = pu - pv + 1
    return D

def heads(T, K, seq):
    A = [-1] * K; Wt = [-1] * K; S = []
    for t in seq:
        ops = T[t]; s = 0
        for k, p, w in ops:
            b = (A[k] if w else Wt[k]) + 1 - p
            if b > s: s = b
        for k, p, w in ops:
            x = s + p
            if x > A[k]: A[k] = x
            if w and x > Wt[k]: Wt[k] = x
        S.append(s)
    return S

def tails(T, lens, K, seq):
    RA = [NEGB] * K; RW = [NEGB] * K; Q = [0] * len(seq)
    for idx in range(len(seq) - 1, -1, -1):
        t = seq[idx]; ops = T[t]; q = lens[t]
        for k, p, w in ops:
            c = p + 1 + (RA[k] if w else RW[k])
            if c > q: q = c
        for k, p, w in ops:
            v = q - p
            if v > RA[k]: RA[k] = v
            if w and v > RW[k]: RW[k] = v
        Q[idx] = q
    return Q

def block_insert_all(D, lens_arr, R, s, t, B):
    """makespan (and longest path through block) for inserting block B (list, in order) at every position 0..m of R"""
    m = len(R); l = len(B)
    Ra = np.asarray(R, dtype=np.int64); Ba = np.asarray(B, dtype=np.int64)
    sa = np.asarray(s, dtype=np.int64); ta = np.asarray(t, dtype=np.int64)
    MR = int((sa + ta).max()) if m else 0
    H = np.full((m + 1, l), NEGB, dtype=np.int64)
    if m:
        H[1:] = np.maximum.accumulate(D[np.ix_(Ra, Ba)] + sa[:, None], axis=0)
    Tm = np.full((l, m + 1), NEGB, dtype=np.int64)
    if m:
        Tm[:, :m] = np.maximum.accumulate((D[np.ix_(Ba, Ra)] + ta[None, :])[:, ::-1], axis=1)[:, ::-1]
    Dbb = D[np.ix_(Ba, Ba)]
    h = []
    for a in range(l):
        v = np.maximum(H[:, a], 0)
        for b in range(a):
            v = np.maximum(v, h[b] + Dbb[b, a])
        h.append(v)
    tt = [None] * l
    for a in range(l - 1, -1, -1):
        v = np.maximum(Tm[a], lens_arr[B[a]])
        for b in range(a + 1, l):
            v = np.maximum(v, tt[b] + Dbb[a, b])
        tt[a] = v
    thr = h[0] + tt[0]
    for a in range(1, l):
        thr = np.maximum(thr, h[a] + tt[a])
    return np.maximum(thr, MR), thr

def search(T, lens, K, D, init, deadline, rng, temp0=0.6, temp1=0.1, lmax=8, stats=None):
    n = len(init); la = np.asarray(lens, dtype=np.int64)
    seq = list(init); cur = cost(T, lens, K, seq); best = cur; bseq = seq[:]
    start = time.time(); span = deadline - start; it = 0
    while True:
        now = time.time()
        if now >= deadline: break
        temp = temp0 * (temp1 / temp0) ** ((now - start) / span)
        it += 1
        l = min(n - 1, 1 + int(rng.expovariate(1.0 / 2.0)) if lmax > 1 else 1)
        l = min(l, lmax)
        a = rng.randrange(n - l + 1)
        B = seq[a:a + l]; R = seq[:a] + seq[a + l:]
        s = heads(T, K, R); t = tails(T, lens, K, R)
        vals, thr = block_insert_all(D, la, R, s, t, B)
        key = vals * 4096 + thr
        key[a] = 1 << 60  # exclude identity
        # pick: best by key with random ties
        mn = key.min(); c = np.flatnonzero(key == mn); p = int(c[rng.randrange(len(c))])
        newc = int(vals[p])
        if newc <= cur or rng.random() < math.exp((cur - newc) / temp):
            seq = R[:p] + B + R[p:]; cur = newc
            if cur < best: best = cur; bseq = seq[:]
    if stats is not None: stats['it'] = it
    return best, bseq

if __name__ == '__main__':
    import workloads, json
    from txn_simulator import Workload
    name = sys.argv[1]; secs = float(sys.argv[2]); seed = int(sys.argv[3]); lmax = int(sys.argv[4])
    t0 = float(sys.argv[5]) if len(sys.argv) > 5 else 0.6
    w = Workload(getattr(workloads, name)); T, L, K = prep(w); n = len(T)
    D = dmatrix(T, n); rng = random.Random(seed)
    # sanity check of insertion formula
    for trial in range(20):
        seq = list(range(n)); rng.shuffle(seq); l = rng.randint(1, 6); a = rng.randrange(n - l + 1)
        B = seq[a:a+l]; R = seq[:a] + seq[a+l:]
        vals, thr = block_insert_all(D, np.asarray(L), R, heads(T, K, R), tails(T, L, K, R), B)
        for p in rng.sample(range(len(R) + 1), 5):
            assert int(vals[p]) == w.get_opt_seq_cost(R[:p] + B + R[p:]), (trial, p)
    init = list(range(n)); rng.shuffle(init)
    st = {}
    b, s = search(T, L, K, D, init, time.time() + secs, rng, temp0=t0, lmax=lmax, stats=st)
    print(name, 'lmax', lmax, 't0', t0, 'seed', seed, 'best', b, 'check', w.get_opt_seq_cost(s), 'iters', st['it'], flush=True)
    json.dump(s, open(f'/workspace/Scratch/r1/logs/blk_{name}_{seed}_{b}.json', 'w'))
