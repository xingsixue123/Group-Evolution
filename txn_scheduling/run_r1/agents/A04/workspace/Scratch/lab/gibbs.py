import sys, math, random, time
import numpy as np
sys.path.insert(0, '/workspace/Scratch/lab')
from kern import *
def gibbs(k, seq, iters, t_hi, t_lo, rng, nprng):
    n = len(seq); cur = k.heads(seq)[1]; best = cur; bestseq = seq[:]
    for it in range(iters):
        T = t_hi * (t_lo / t_hi) ** (it / iters)
        t = rng.randrange(n)
        s2, costs = k.scan(seq, t)
        m = costs.min()
        w = np.exp(-(costs - m) / T)
        r = int(np.searchsorted(np.cumsum(w), nprng.random() * w.sum()))
        r = min(r, n - 1)
        seq = s2[:r] + [t] + s2[r:]; cur = int(costs[r])
        if cur < best: best = cur; bestseq = seq[:]
    return best, bestseq
if __name__ == '__main__':
    w = sys.argv[1]; iters = int(sys.argv[2]); seed = int(sys.argv[3]); thi = float(sys.argv[4]); tlo = float(sys.argv[5])
    wl, txns, nk = load(w); k = K(txns, nk)
    rng = random.Random(seed); nprng = np.random.default_rng(seed)
    seq = list(range(100)); rng.shuffle(seq); t0 = time.time()
    b, s = gibbs(k, seq, iters, thi, tlo, rng, nprng)
    print(f'gibbs W{w} iters={iters} seed={seed} T={thi}->{tlo} best={b} check={wl.get_opt_seq_cost(s)} secs={time.time()-t0:.0f}', flush=True)
