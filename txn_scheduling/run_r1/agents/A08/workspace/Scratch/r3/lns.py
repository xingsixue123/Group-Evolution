import sys, random, time, math, json
sys.path.insert(0, '/app'); sys.path.insert(0, '/workspace/Scratch/r3')
from txn_simulator import Workload
import workloads as W
from core import Prep
from lagmodel import *

def ins_profile(r, x, A, Lm1):
    h, tl = heads_tails(r, A, Lm1)
    Mm = int((h + tl).max())
    H = np.empty(len(r) + 1, dtype=np.int64); H[0] = 1
    H[1:] = np.maximum(np.maximum.accumulate(h + A[r, x]), 1)
    T = np.empty(len(r) + 1, dtype=np.int64); T[-1] = Lm1[x]
    T[:-1] = np.maximum(np.maximum.accumulate((A[x, r] + tl)[::-1])[::-1], Lm1[x])
    return Mm, H + T

wi, seed, T, kmin, kmax, temp = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), float(sys.argv[6])
w = Workload([W.WORKLOAD_1, W.WORKLOAD_2, W.WORKLOAD_3][wi]); P = Prep(w); A = lag_matrix(P); Lm1 = P.Lv - 1; n = P.n
rng = random.Random(seed)
q = np.array(rng.sample(range(n), n))
h, tl = heads_tails(q, A, Lm1); M = int((h + tl).max()); f = M
best = (M, q.copy()); t0 = time.time(); it = 0; hist = []
while time.time() - t0 < T:
    it += 1
    k = rng.randint(kmin, kmax)
    mode = rng.random()
    h, tl = heads_tails(q, A, Lm1)
    if mode < 0.4:   # segment
        i = rng.randrange(n - k + 1); rem = list(range(i, i + k))
    elif mode < 0.7:  # critical nodes
        crit = list(np.nonzero(h + tl >= M - 1)[0]); rng.shuffle(crit); rem = crit[:k]
    else:
        rem = rng.sample(range(n), k)
    xs = [int(q[i]) for i in rem]
    r = np.delete(q, rem)
    rng.shuffle(xs)
    for x in xs:
        Mm, thr = ins_profile(r, x, A, Lm1)
        val = np.maximum(Mm, thr)
        mv = val.min(); ok = np.nonzero(val == mv)[0]
        tt = thr[ok]; ok = ok[tt == tt.min()]
        p = int(ok[rng.randrange(len(ok))])
        r = np.insert(r, p, x)
    h2, tl2 = heads_tails(r, A, Lm1); M2 = int((h2 + tl2).max())
    if M2 <= M or rng.random() < math.exp(-(M2 - M) / temp):
        q = r; M = M2
        if M < best[0]: best = (M, q.copy()); hist.append((round(time.time() - t0, 1), M))
print('W%d LNS k%d-%d temp %g seed %d: best %d (sim %d) iters %d' % (wi+1, kmin, kmax, temp, seed, best[0], w.get_opt_seq_cost(list(best[1])), it), hist[-4:], flush=True)
json.dump([int(v) for v in best[1]], open('/workspace/Scratch/r3/lns_w%d_%d.json' % (wi+1, seed), 'w'))
