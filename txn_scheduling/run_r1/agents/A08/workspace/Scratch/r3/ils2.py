import sys, random, time, math, json
sys.path.insert(0, '/app'); sys.path.insert(0, '/workspace/Scratch/r3')
from txn_simulator import Workload
import workloads as W
from core import Prep
from lagmodel import *
wi, seed, T, variant = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3]), sys.argv[4]
par = float(sys.argv[5]) if len(sys.argv) > 5 else 0.5
w = Workload([W.WORKLOAD_1, W.WORKLOAD_2, W.WORKLOAD_3][wi]); P = Prep(w); A = lag_matrix(P); Lm1 = P.Lv - 1; n = P.n
rng = random.Random(seed); np.random.seed(seed)
q = np.array(rng.sample(range(n), n))
h, tl = heads_tails(q, A, Lm1); M = int((h + tl).max())
best = (M, q.copy()); t0 = time.time(); it = 0; hist = []; last_imp = 0
while time.time() - t0 < T:
    it += 1
    if rng.random() < 0.7:
        h, tl = heads_tails(q, A, Lm1)
        crit = np.nonzero(h + tl == M)[0]
        xp = int(crit[rng.randrange(len(crit))])
    else:
        xp = rng.randrange(n)
    Mm, thr, r = reloc_profile(q, xp, A, Lm1)
    val = np.maximum(Mm, thr)
    x = q[xp]
    if variant == 'soft':
        sc = (val - val.min()) * 10.0 + (thr - thr.min()) / par
        pr = np.exp(-sc); pr /= pr.sum()
        p = int(np.searchsorted(np.cumsum(pr), rng.random() * 0.999999))
    else:
        mv = val.min()
        ok = np.nonzero(val == mv)[0]
        tt = thr[ok]; ok = ok[tt == tt.min()]
        p = int(ok[rng.randrange(len(ok))])
    q = np.insert(r, p, x)
    M = int(val[p])
    if M < best[0]: best = (M, q.copy()); hist.append((round(time.time()-t0,1), M)); last_imp = it
    if variant == 'kick' and it - last_imp > par:
        q = best[1].copy()
        for _ in range(rng.randint(2, 6)):
            i = rng.randrange(n); j = rng.randrange(n); xx = q[i]; q = np.insert(np.delete(q, i), j, xx)
        h, tl = heads_tails(q, A, Lm1); M = int((h + tl).max()); last_imp = it
json.dump([int(v) for v in best[1]], open('/workspace/Scratch/r3/ils2_w%d_%s_%d.json' % (wi+1, variant, seed), 'w'))
print('W%d %s %g seed %d: best %d (sim %d) iters %d' % (wi+1, variant, par, seed, best[0], w.get_opt_seq_cost(list(best[1])), it), hist[-4:], flush=True)
