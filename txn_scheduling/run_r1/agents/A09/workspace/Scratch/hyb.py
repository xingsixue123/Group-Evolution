import sys, random, time, pickle
sys.path.insert(0, '/workspace/Scratch'); sys.path.insert(0, '/app')
import numpy as np
from tcol import TimeCSP, topo_order
from core import Fast
from model import pair_weights
from ht import HT, delay_matrix
from txn_simulator import Workload
from workloads import *
w = Workload(WORKLOAD_1); f = Fast(w); Wm, L = pair_weights(w); D, Ln = delay_matrix(w); h = HT(D, Ln)
seq = pickle.load(open(sys.argv[1], 'rb')); M0 = h.cost(seq)
s = h.heads(seq); st = np.zeros(100, np.int64); st[np.array(seq)] = s
csp = TimeCSP(Wm, L, 200); rng = random.Random(int(sys.argv[2]))
M = M0 - 1
for M in range(M0 - 1, M0 - 4, -1):
    # remove 1 unit of time: shift everything after a random cut point down by 1
    cut = rng.randint(1, M - 15)
    s2 = np.where(st > cut, st - 1, st); s2 = np.minimum(s2, M - 15)
    t = time.time(); c, bs, it = csp.solve(s2, M, float(sys.argv[3]), rng)
    order, ok = topo_order(bs, Wm)
    print('M', M, 'conflicts', c, 'iters', it, f'{time.time()-t:.1f}s', ok, 'order mk', f.cost(order), flush=True)
    if c > 0: break
    st = bs
