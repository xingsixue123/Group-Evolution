import sys, math, random, time
import numpy as np
sys.path.insert(0, '/workspace/Scratch/lab')
from kern import *
def critcount(k, seq):
    H, ms = k.heads(seq); Q = k.tails(seq)
    return ms, sum(1 for h, q in zip(H, Q) if h + q == ms)
def tabu(k, seq, secs, rng, sample=25, tenure=12, ntie=6):
    n = len(seq); cur, cc = critcount(k, seq); best = cur; bestseq = seq[:]
    tabu_until = [0] * n; it = 0; t0 = time.time(); hist = []
    while time.time() - t0 < secs:
        it += 1
        cands = []  # (cost, t, r, s2)
        ts = rng.sample(range(n), sample)
        bestc = None
        for t in ts:
            s2, costs = k.scan(seq, t)
            oldr = seq.index(t)
            costs = costs.copy(); costs[oldr] = 10**9  # forbid no-op
            m = int(costs.min())
            if tabu_until[t] > it and m >= best: continue
            if bestc is None or m < bestc:
                bestc = m; cands = []
            if m == bestc:
                rs = np.flatnonzero(costs == m)
                for r in rs[rng.randrange(len(rs))::max(1, len(rs))][:1]:
                    cands.append((t, int(r), s2))
        if not cands: continue
        if len(cands) > ntie: cands = rng.sample(cands, ntie)
        choice = None
        for t, r, s2 in cands:
            s3 = s2[:r] + [t] + s2[r:]
            ms, c = critcount(k, s3)
            if choice is None or c < choice[0]: choice = (c, t, s3, ms)
        cc, t, seq, cur = choice
        tabu_until[t] = it + tenure
        if cur < best: best = cur; bestseq = seq[:]; hist.append((round(time.time()-t0), best))
    return best, bestseq, it, hist
if __name__ == '__main__':
    w = sys.argv[1]; secs = float(sys.argv[2]); seed = int(sys.argv[3]); sample = int(sys.argv[4]); tenure = int(sys.argv[5])
    wl, txns, nk = load(w); k = K(txns, nk); rng = random.Random(seed)
    seq = list(range(100)); rng.shuffle(seq)
    b, s, it, hist = tabu(k, seq, secs, rng, sample, tenure)
    print(f'tabu W{w} secs={secs} seed={seed} sample={sample} tenure={tenure} best={b} check={wl.get_opt_seq_cost(s)} iters={it} hist={hist[-6:]}', flush=True)
