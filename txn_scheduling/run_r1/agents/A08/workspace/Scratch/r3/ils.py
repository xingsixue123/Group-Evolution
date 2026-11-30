import sys, random, time, math, json
sys.path.insert(0, '/app'); sys.path.insert(0, '/workspace/Scratch/r3')
from txn_simulator import Workload
import workloads as W
from core import Prep
from lagmodel import *
wi, seed, T, variant = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3]), sys.argv[4]
temp = float(sys.argv[5]) if len(sys.argv) > 5 else 0.5
w = Workload([W.WORKLOAD_1, W.WORKLOAD_2, W.WORKLOAD_3][wi]); P = Prep(w); A = lag_matrix(P); Lm1 = P.Lv - 1; n = P.n
rng = random.Random(seed); np.random.seed(seed)
q = np.array(rng.sample(range(n), n))
h, tl = heads_tails(q, A, Lm1); M = int((h + tl).max())
best = (M, q.copy()); t0 = time.time(); it = 0; hist = []
while time.time() - t0 < T:
    it += 1
    if variant in ('crit', 'critsa') and rng.random() < 0.7:
        h, tl = heads_tails(q, A, Lm1)
        crit = np.nonzero(h + tl == M)[0]
        xp = int(crit[rng.randrange(len(crit))])
    else:
        xp = rng.randrange(n)
    Mm, thr, r = reloc_profile(q, xp, A, Lm1)
    val = np.maximum(Mm, thr)
    x = q[xp]
    if variant in ('sa', 'critsa'):
        # Metropolis over a random position
        cutoff = M - temp * math.log(1 - rng.random())
        ok = np.nonzero(val <= cutoff)[0]
        ok = ok[ok != xp]
        if len(ok) == 0: continue
        # prefer strictly better
        mv = val[ok].min()
        if mv < M: ok = ok[val[ok] == mv]
        p = int(ok[rng.randrange(len(ok))])
    else:
        mv = val.min()
        ok = np.nonzero(val == mv)[0]
        # tie-break on path through x
        tt = thr[ok]; ok = ok[tt == tt.min()]
        p = int(ok[rng.randrange(len(ok))])
    q = np.insert(r, p, x)
    M = int(val[p])
    if M < best[0]: best = (M, q.copy()); hist.append((round(time.time()-t0,1), M))
json.dump([int(v) for v in best[1]], open('/workspace/Scratch/r3/ils_w%d_%s_%d.json' % (wi+1, variant, seed), 'w'))
print('W%d %s seed %d temp %g: best %d (sim %d) iters %d' % (wi+1, variant, seed, temp, best[0], w.get_opt_seq_cost(list(best[1])), it), hist[-5:], flush=True)
