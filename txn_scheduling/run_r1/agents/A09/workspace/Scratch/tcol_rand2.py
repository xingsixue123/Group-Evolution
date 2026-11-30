import sys, random, time
sys.path.insert(0, '/workspace/Scratch'); sys.path.insert(0, '/app')
import numpy as np
from tcol import TimeCSP, topo_order
from core import Fast
from model import pair_weights
from txn_simulator import Workload
from workloads import *
w = Workload(WORKLOAD_1); f = Fast(w); Wm, L = pair_weights(w)
csp = TimeCSP(Wm, L, 200); rng = random.Random(int(sys.argv[1]))
M = 165; s = np.array([rng.randint(1, M - 15) for _ in range(100)])
T0 = time.time()
while M > 130 and time.time() - T0 < float(sys.argv[2]):
    t = time.time(); c, bs, it = csp.solve(s, M, 60, rng)
    order, ok = topo_order(bs, Wm)
    print('M', M, 'conflicts', c, 'iters', it, f'{time.time()-t:.1f}s', 'acyclic', ok, 'order mk', f.cost(order), flush=True)
    if c > 0: break
    s = bs.copy(); M -= 1
    s = np.minimum(s, M - 15)
