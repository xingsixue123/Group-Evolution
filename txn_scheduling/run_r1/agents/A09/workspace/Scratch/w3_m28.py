import sys, random, time
sys.path.insert(0, '/workspace/Scratch'); sys.path.insert(0, '/app')
import numpy as np
from tcol import TimeCSP
from tcolw import WCSP
from model import pair_weights
from txn_simulator import Workload
from workloads import *
w = Workload(WORKLOAD_3); Wm, L = pair_weights(w)
mode, sd, tl, M = sys.argv[1], int(sys.argv[2]), float(sys.argv[3]), int(sys.argv[4])
rng = random.Random(sd)
csp = TimeCSP(Wm, L, 60) if mode == 'u' else WCSP(Wm, L, 60)
s = np.array([rng.randint(1, M - 8) for _ in range(100)])
c, bs, it = csp.solve(s, M, tl, rng)
print(mode, 'seed', sd, 'M', M, 'best conflicts', c, 'iters', it, flush=True)
