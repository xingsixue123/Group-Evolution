import sys, random
sys.path.insert(0, '/workspace/Scratch'); sys.path.insert(0, '/app')
import numpy as np
from tcol import TimeCSP
from core import Fast
from model import pair_weights
from txn_simulator import Workload
from workloads import *
w = Workload(WORKLOAD_1); f = Fast(w); Wm, L = pair_weights(w)
csp = TimeCSP(Wm, L, 200); rng = random.Random(1); M = 162
s = np.array([rng.randint(1, M - 15) for _ in range(100)])
c, bs, it = csp.solve(s, M, 60, rng)
viol = 0; both = 0; wrongdir = 0
for i in range(100):
    for j in range(i + 1, 100):
        d = bs[j] - bs[i]
        a = d >= Wm[i][j]; b = -d >= Wm[j][i]
        if not (a or b): viol += 1
        if a and b: both += 1
print('conflicts', c, 'violated pairs', viol, 'both', both)
# simulate sorted order and compare starts
order = sorted(range(100), key=lambda i: bs[i])
st = {}
for idx, j in enumerate(order):
    st[j] = max([1] + [st[i] + Wm[i][j] for i in order[:idx]])
diff = [(st[j] - bs[j]) for j in order]
print('max start excess', max(diff), 'first txns', [(int(bs[j]), st[j]) for j in order[:10]])
