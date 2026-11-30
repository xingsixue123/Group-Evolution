import sys, random, time, math
sys.path.insert(0, '/app'); sys.path.insert(0, '/workspace/Cand/v1')
import initial_program as C
from txn_simulator import Workload
from workloads import WORKLOAD_3
secs, seed, T, kmin, kmax = float(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5])
rng = random.Random(seed); w = Workload(WORKLOAD_3); D, L, lb = C._delay_matrix(w); n = 100
t0 = time.time(); res = []
while time.time() - t0 < secs:
    seq = C._construct(D, L, n, rng); cur = C._makespan(D, L, seq)
    c, s = C._iterated_greedy(D, L, seq, cur, time.time() + float(sys.argv[6]), rng, kmin, kmax, T, lb)
    res.append(c)
print(sys.argv[1:], sorted(res))
