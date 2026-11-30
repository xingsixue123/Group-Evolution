import sys, random, time, math, collections
sys.path.insert(0, '/app'); sys.path.insert(0, '/workspace/Cand/v2')
import initial_program as C
from txn_simulator import Workload
from workloads import WORKLOAD_3
secs, seed, T, kmin, kmax, rl = float(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), float(sys.argv[6])
rng = random.Random(seed); w = Workload(WORKLOAD_3); D, L, lb = C._delay_matrix(w); E = C._Engine(D, L); n = 100
t0 = time.time(); res = collections.Counter()
while time.time() - t0 < secs:
    seq, cur = C._construct(E, n, rng)
    c, s = C._iterated_greedy(E, seq, cur, time.time() + rl, rng, kmin, kmax, T, lb)
    res[c] += 1
print(sys.argv[1:], sorted(res.items()))
