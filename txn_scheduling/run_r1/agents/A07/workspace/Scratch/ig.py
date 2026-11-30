import sys, random, time, math
import numpy as np
from fe import *
from srch import neh
def ig(D, L, seq, secs, rng, kmin, kmax, T):
    n = len(seq); cur = makespan(D, L, seq); best = cur; bseq = seq[:]
    t0 = time.time(); it = 0
    while time.time() - t0 < secs:
        it += 1
        k = rng.randint(kmin, kmax)
        rem = set(rng.sample(range(n), k))
        rest = [t for i, t in enumerate(seq) if i not in rem]
        rem_t = [seq[i] for i in rem]; rng.shuffle(rem_t)
        for t in rem_t:
            vals, _ = insert_all(D, L, rest, t)
            mn = vals.min(); c = np.flatnonzero(vals == mn); p = int(c[rng.randrange(len(c))])
            rest.insert(p, t)
        c = int(vals[p])
        if c <= cur or rng.random() < math.exp((cur - c) / T):
            seq = rest; cur = c
            if c < best: best = c; bseq = seq[:]
    return best, bseq, it
if __name__ == '__main__':
    W = {'1': WORKLOAD_1, '2': WORKLOAD_2, '3': WORKLOAD_3}[sys.argv[1]]
    secs, seed, kmin, kmax, T = float(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), float(sys.argv[6])
    rng = random.Random(seed); w = Workload(W); D, L = build(w)
    seq = neh(D, L, w.num_txns, rng)
    b, bs, it = ig(D, L, seq, secs, rng, kmin, kmax, T)
    print(sys.argv[1:], 'ig', b, 'check', w.get_opt_seq_cost(bs), 'it', it)
