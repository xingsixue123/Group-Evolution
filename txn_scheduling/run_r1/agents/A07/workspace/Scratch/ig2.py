import sys, random, time, math
import numpy as np
from fe import *
def insert_all2(D, L, rest, t):
    s = heads(D, L, rest); q = tails(D, L, rest)
    M0 = int((s + q).max())
    a = s + D[rest, t]; b = D[t, rest] + q; m = len(rest)
    h = np.empty(m+1, dtype=np.int64); h[0] = 1
    h[1:] = np.maximum(np.maximum.accumulate(a), 1)
    tl = np.empty(m+1, dtype=np.int64); tl[m] = L[t]-1
    tl[:m] = np.maximum(np.maximum.accumulate(b[::-1])[::-1], L[t]-1)
    return np.maximum(M0, h + tl), h + tl
def choose(vals, thr, rng, tb):
    mn = vals.min()
    if tb == 0:
        c = np.flatnonzero(vals == mn)
    else:
        key = vals * 1000 + thr
        c = np.flatnonzero(key == key.min())
    return int(c[rng.randrange(len(c))])
def neh(D, L, n, rng, tb):
    order = rng.sample(range(n), n); seq = [order[0]]
    for t in order[1:]:
        vals, thr = insert_all2(D, L, seq, t); seq.insert(choose(vals, thr, rng, tb), t)
    return seq
def ig(D, L, seq, secs, rng, kmin, kmax, T, tb):
    n = len(seq); cur = makespan(D, L, seq); best = cur; bseq = seq[:]
    t0 = time.time(); it = 0; hist = []
    while time.time() - t0 < secs:
        it += 1
        k = rng.randint(kmin, kmax)
        rem = set(rng.sample(range(n), k))
        rest = [t for i, t in enumerate(seq) if i not in rem]
        rem_t = [seq[i] for i in rem]; rng.shuffle(rem_t)
        for t in rem_t:
            vals, thr = insert_all2(D, L, rest, t); p = choose(vals, thr, rng, tb); rest.insert(p, t)
        c = int(vals[p])
        if c <= cur or rng.random() < math.exp((cur - c) / T):
            seq = rest; cur = c
            if c < best: best = c; bseq = seq[:]; hist.append((round(time.time()-t0), c))
    return best, bseq, it, hist
if __name__ == '__main__':
    W = {'1': WORKLOAD_1, '2': WORKLOAD_2, '3': WORKLOAD_3}[sys.argv[1]]
    secs, seed, kmin, kmax, T, tb = float(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), float(sys.argv[6]), int(sys.argv[7])
    rng = random.Random(seed); w = Workload(W); D, L = build(w)
    seq = neh(D, L, w.num_txns, rng, tb)
    b, bs, it, hist = ig(D, L, seq, secs, rng, kmin, kmax, T, tb)
    print(sys.argv[1:], 'ig', b, 'check', w.get_opt_seq_cost(bs), 'it', it, hist[-4:])
