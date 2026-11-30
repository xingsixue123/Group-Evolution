import sys, random, time
sys.path.insert(0, '/workspace/Scratch'); sys.path.insert(0, '/app')
import numpy as np
from tcol import TimeCSP
from core import Fast
from model import pair_weights
from txn_simulator import Workload
from workloads import *
w = Workload(WORKLOAD_1); f = Fast(w); Wm, L = pair_weights(w)
csp = TimeCSP(Wm, L, 200); rng = random.Random(1)
for M in (175, 168, 162):
    s = np.array([rng.randint(1, M - 15) for _ in range(100)])
    t = time.time(); c, bs, it = csp.solve(s, M, 60, rng)
    order = sorted(range(100), key=lambda i: bs[i])
    print('M', M, 'conflicts', c, 'iters', it, f'{time.time()-t:.1f}s', 'order mk', f.cost(order), flush=True)
