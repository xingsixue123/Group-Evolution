import sys, random, time, math
import numpy as np
from fe import *
from ig2 import insert_all2, neh, choose
def hb(D, L, seq, secs, rng, T0, T1, lam):
    n = len(seq); cur = makespan(D, L, seq); best = cur; bseq = seq[:]
    t0 = time.time(); it = 0; hist = []
    while True:
        el = time.time() - t0
        if el > secs: break
        T = T0 * (T1/T0) ** (el/secs); it += 1
        i = rng.randrange(n); t = seq[i]; rest = seq[:i] + seq[i+1:]
        vals, thr = insert_all2(D, L, rest, t)
        E = vals + lam * thr
        w = np.exp(-(E - E.min())/T); c = np.cumsum(w)
        p = min(int(np.searchsorted(c, rng.random() * c[-1])), n-1)
        seq = rest[:p] + [t] + rest[p:]; cur = int(vals[p])
        if cur < best: best = cur; bseq = seq[:]; hist.append((round(el), cur))
    return best, bseq, it, hist
if __name__ == '__main__':
    W = {'1': WORKLOAD_1, '2': WORKLOAD_2, '3': WORKLOAD_3}[sys.argv[1]]
    secs, seed, T0, T1, lam = float(sys.argv[2]), int(sys.argv[3]), float(sys.argv[4]), float(sys.argv[5]), float(sys.argv[6])
    rng = random.Random(seed); w = Workload(W); D, L = build(w)
    seq = neh(D, L, w.num_txns, rng, 1)
    b, bs, it, hist = hb(D, L, seq, secs, rng, T0, T1, lam)
    print(sys.argv[1:], 'hb', b, 'check', w.get_opt_seq_cost(bs), 'it', it, hist[-3:])
