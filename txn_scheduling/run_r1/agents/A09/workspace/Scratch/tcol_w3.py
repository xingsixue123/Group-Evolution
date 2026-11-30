import sys, random, time
sys.path.insert(0, '/workspace/Scratch'); sys.path.insert(0, '/app')
import numpy as np
from tcol import TimeCSP, topo_order
from core import Fast
from model import pair_weights
from txn_simulator import Workload
from workloads import *
w = Workload(WORKLOAD_3); f = Fast(w); Wm, L = pair_weights(w)
csp = TimeCSP(Wm, L, 60); rng = random.Random(int(sys.argv[1]))
M = 36; s = np.array([rng.randint(1, M - 8) for _ in range(100)])
while M > 24:
    t = time.time(); c, bs, it = csp.solve(s, M, float(sys.argv[2]), rng)
    order, ok = topo_order(bs, Wm)
    print('M', M, 'conflicts', c, 'iters', it, f'{time.time()-t:.1f}s', 'acyclic', ok, 'order mk', f.cost(order), flush=True)
    if c > 0: break
    s = bs.copy(); M -= 1; s = np.minimum(s, M - 8)
