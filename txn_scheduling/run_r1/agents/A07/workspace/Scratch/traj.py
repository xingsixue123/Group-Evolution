import sys, random, time, math
sys.path.insert(0, '/app'); sys.path.insert(0, '/workspace/Cand/v1')
import initial_program as C
from txn_simulator import Workload
from workloads import WORKLOAD_1, WORKLOAD_2, WORKLOAD_3
W = {'1': WORKLOAD_1, '2': WORKLOAD_2, '3': WORKLOAD_3}[sys.argv[1]]
secs, seed, T = float(sys.argv[2]), int(sys.argv[3]), float(sys.argv[4])
rng = random.Random(seed); w = Workload(W); D, L, lb = C._delay_matrix(w); n = w.num_txns
seq = C._construct(D, L, n, rng); cur = C._makespan(D, L, seq)
t0 = time.time(); hist = []
end = t0 + secs; best = cur
while time.time() < end:
    c, s = C._iterated_greedy(D, L, seq, cur, min(end, time.time() + 10), rng, 4, 10, T, lb)
    seq, cur = s, c  # continue from best of chunk
    hist.append((round(time.time() - t0), c))
print(sys.argv[1:], hist)
