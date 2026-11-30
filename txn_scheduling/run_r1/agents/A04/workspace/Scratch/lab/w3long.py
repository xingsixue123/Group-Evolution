import sys, random, time
sys.path.insert(0,'/app'); sys.path.insert(0, '/workspace/Scratch/c2')
import initial_program as P
from txn_simulator import Workload
from workloads import WORKLOAD_3
import collections
wl = Workload(WORKLOAD_3); txns, nk = P._compile(wl); cost = P._make_cost(txns, nk)
kern = P._Kernel(txns, nk)
seed = int(sys.argv[1]); rng = random.Random(seed); res = collections.Counter()
t0 = time.time()
while time.time() - t0 < float(sys.argv[2]):
    b, s = P._layer_orders(txns, nk, cost, rng, 5, time.time() + 100)
    b2, s2 = P._gibbs(kern, s, 10, 0.5, 0.1, rng, 25)
    res[min(b, b2)] += 1
print(seed, dict(res), flush=True)
