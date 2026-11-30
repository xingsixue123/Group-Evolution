import sys, random, time, pickle
import numpy as np
sys.path.insert(0, '/app'); sys.path.insert(0, '/workspace/Cand/v1')
import initial_program as C
from txn_simulator import Workload
from workloads import WORKLOAD_1
seed=int(sys.argv[1])
rng = random.Random(seed); w = Workload(WORKLOAD_1); D, L, lb = C._delay_matrix(w); n = 100
s = C._construct(D, L, n, rng); c = C._makespan(D, L, s)
c, s = C._iterated_greedy(D, L, s, c, time.time() + float(sys.argv[2]), rng, 4, 10, 0.35, lb)
pickle.dump((c, s), open(f'w1sol_{seed}.pkl', 'wb'))
h = C._heads(D, s); q = C._tails(D, L, s); M = int((h + q).max())
print('M', M, 'critical nodes', int(((h + q) == M).sum()))
print('slack hist', np.bincount(M - (h + q))[:8])
# binding edges between consecutive
Dp = D[np.ix_(s, s)]
cons = [int(Dp[i, i+1]) for i in range(n-1)]
print('consecutive d hist', np.bincount(np.array(cons) + 1))
print('start increments hist', np.bincount(np.diff(h) - np.diff(h).min()), 'min', np.diff(h).min())
# for each i, which pred binds
bind = []
for i in range(1, n):
    v = h[:i] + Dp[:i, i]
    j = int(np.argmax(v))
    if v[j] >= 1 and v[j] == h[i]: bind.append(i - j)
print('binding back-distance hist', np.bincount(bind)[:20])
