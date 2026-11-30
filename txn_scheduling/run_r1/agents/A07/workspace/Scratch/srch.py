import sys, random, time, math
import numpy as np
from fe import *
def neh(D, L, n, rng, order=None):
    order = order or rng.sample(range(n), n)
    seq = [order[0]]
    for t in order[1:]:
        vals, _ = insert_all(D, L, seq, t)
        mn = vals.min(); c = np.flatnonzero(vals == mn)
        p = int(c[rng.randrange(len(c))]); seq.insert(p, t)
    return seq
def sa(D, L, seq, secs, rng, T0=1.0, T1=0.05, eps=0.0):
    n = len(seq); cur = makespan(D, L, seq); best = cur; bseq = seq[:]
    t0 = time.time(); it = 0
    while True:
        el = time.time() - t0
        if el > secs: break
        T = T0 * (T1/T0) ** (el/secs)
        it += 1
        i = rng.randrange(n); t = seq[i]; rest = seq[:i] + seq[i+1:]
        vals, M0 = insert_all(D, L, rest, t)
        E = vals.astype(float)
        if eps:
            s = heads(D, L, rest)  # unused placeholder
        w = np.exp(-(E - E.min())/T); w /= w.sum()
        p = int(np.searchsorted(np.cumsum(w), rng.random()))
        p = min(p, n-1)
        seq = rest[:p] + [t] + rest[p:]; cur = int(vals[p])
        if cur < best: best = cur; bseq = seq[:]
    return best, bseq, it
if __name__ == '__main__':
    W = {'1': WORKLOAD_1, '2': WORKLOAD_2, '3': WORKLOAD_3}[sys.argv[1]]
    secs = float(sys.argv[2]); seed = int(sys.argv[3]); T0 = float(sys.argv[4]); T1 = float(sys.argv[5])
    rng = random.Random(seed); w = Workload(W); D, L = build(w)
    seq = neh(D, L, w.num_txns, rng); m0 = makespan(D, L, seq)
    b, bs, it = sa(D, L, seq, secs, rng, T0, T1)
    print(sys.argv[1:], 'neh', m0, 'sa', b, 'check', w.get_opt_seq_cost(bs), 'it', it)
