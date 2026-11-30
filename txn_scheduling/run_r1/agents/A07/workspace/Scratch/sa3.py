import sys, random, time, math
import numpy as np
from fe import *
from srch import neh
def energy(D, L, seq, lam, mode):
    s = heads(D, L, seq); e = s + L[seq] - 1; M = int(e.max())
    if mode == 0: sec = e.mean()
    elif mode == 1: sec = np.sort(e)[-10:].mean()
    else: sec = (np.exp(e - M)).sum()
    return M + lam * sec, M
def sa(D, L, seq, secs, rng, T0, T1, lam, mode):
    n = len(seq); cur, M = energy(D, L, seq, lam, mode); best = M; bseq = seq[:]
    t0 = time.time(); it = 0
    while True:
        el = time.time() - t0
        if el > secs: break
        T = T0 * (T1/T0) ** (el/secs); it += 1
        new = seq[:]
        r = rng.random()
        if r < 0.5:
            i = rng.randrange(n); j = rng.randrange(n); t = new.pop(i); new.insert(j, t)
        elif r < 0.8:
            i = rng.randrange(n); j = rng.randrange(n); new[i], new[j] = new[j], new[i]
        else:
            k = rng.randint(2, 6); i = rng.randrange(n-k); seg = new[i:i+k]; del new[i:i+k]
            j = rng.randrange(len(new)+1); new[j:j] = seg
        c, M = energy(D, L, new, lam, mode)
        if c <= cur or rng.random() < math.exp((cur-c)/T):
            seq = new; cur = c
            if M < best: best = M; bseq = seq[:]
    return best, bseq, it
if __name__ == '__main__':
    W = {'1': WORKLOAD_1, '2': WORKLOAD_2, '3': WORKLOAD_3}[sys.argv[1]]
    secs, seed, T0, T1, lam, mode = float(sys.argv[2]), int(sys.argv[3]), float(sys.argv[4]), float(sys.argv[5]), float(sys.argv[6]), int(sys.argv[7])
    rng = random.Random(seed); w = Workload(W); D, L = build(w)
    seq = neh(D, L, w.num_txns, rng)
    b, bs, it = sa(D, L, seq, secs, rng, T0, T1, lam, mode)
    print(sys.argv[1:], 'sa', b, 'check', w.get_opt_seq_cost(bs), 'it', it)
