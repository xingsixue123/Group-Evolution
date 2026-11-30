import sys, random, time, json
sys.path.insert(0, '/app'); sys.path.insert(0, '/workspace/Scratch/r3')
from txn_simulator import Workload
import workloads as W
from core import Prep
from lagmodel import *
from window import window_opt
wi = int(sys.argv[1]); k = int(sys.argv[2])
w = Workload([W.WORKLOAD_1, W.WORKLOAD_2, W.WORKLOAD_3][wi]); P = Prep(w); A = lag_matrix(P); Lm1 = P.Lv - 1; n = P.n
q = np.array(json.load(open(sys.argv[3])))
h, tl = heads_tails(q, A, Lm1); M = int((h + tl).max()); print('start', M, w.get_opt_seq_cost(list(q)))
t0 = time.time(); imp = 0
for p in range(0, n - k + 1):
    M2, nq, Mr = window_opt(q, p, k, A, Lm1, M)
    if nq is not None:
        assert w.get_opt_seq_cost(list(nq)) == M2, (M2, w.get_opt_seq_cost(list(nq)))
        imp += 1; q = nq; M = M2
print('after sweep k=%d: %d, improving windows %d, %.1f s' % (k, M, imp, time.time() - t0))
