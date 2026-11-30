import sys, pickle, itertools, time
import numpy as np
sys.path.insert(0, '/app'); sys.path.insert(0, '/workspace/Cand/v1')
import initial_program as C
from txn_simulator import Workload
from workloads import WORKLOAD_1
w = Workload(WORKLOAD_1); D, L, lb = C._delay_matrix(w)
c, s = pickle.load(open(sys.argv[1], 'rb')); k = int(sys.argv[2])
M = C._makespan(D, L, s); print('M', M)
better = 0; equal = 0; t0 = time.time()
for i in range(0, 100 - k + 1):
    win = s[i:i+k]
    for perm in itertools.permutations(win):
        if list(perm) == win: continue
        ns = s[:i] + list(perm) + s[i+k:]
        m = C._makespan(D, L, ns)
        if m < M: better += 1; print('improve at', i, m); break
        elif m == M: equal += 1
print('better', better, 'equal', equal, round(time.time() - t0))
