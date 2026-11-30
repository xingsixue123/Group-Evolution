import sys, random, time
sys.path.insert(0, '/app'); sys.path.insert(0, '/workspace/Scratch/r3')
from txn_simulator import Workload
import workloads as W
from core import Prep
from lagmodel import *
for wi, src in enumerate([W.WORKLOAD_1, W.WORKLOAD_2, W.WORKLOAD_3]):
    w = Workload(src); P = Prep(w); A = lag_matrix(P); Lm1 = P.Lv - 1; n = P.n
    bad = 0
    for trial in range(30):
        q = np.random.permutation(n)
        h, tl = heads_tails(q, A, Lm1)
        if int((h + tl).max()) != P.eval(list(q)): bad += 1
        xp = random.randrange(n)
        Mm, thr, r = reloc_profile(q, xp, A, Lm1)
        for p in random.sample(range(n), 10):
            qq = list(r[:p]) + [q[xp]] + list(r[p:])
            if max(Mm, int(thr[p])) != w.get_opt_seq_cost(qq): bad += 1
    t0 = time.time()
    for _ in range(50): reloc_profile(q, random.randrange(n), A, Lm1)
    print(wi + 1, 'mismatches', bad, 'reloc_profile %.2f ms' % ((time.time() - t0) / 50 * 1e3))
