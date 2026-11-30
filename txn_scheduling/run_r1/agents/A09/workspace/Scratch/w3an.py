import sys, random, json, collections, pickle
sys.path.insert(0, '/workspace/Scratch'); sys.path.insert(0, '/app')
import numpy as np
from mig import mig
from ht import delay_matrix, HT
from txn_simulator import Workload
from workloads import *
w = Workload(WORKLOAD_3); D, L = delay_matrix(w); h = HT(D, L)
best, bseq, it = mig(D, L, 32, 40, seed=7)
bseq = [int(x) for x in bseq]
pickle.dump(bseq, open('w3_29.pkl', 'wb'))
s = h.heads(bseq); st = {j: int(s[i]) for i, j in enumerate(bseq)}
d = [t.split() for t in json.loads(WORKLOAD_3).values()]
typ = {i: ('A' if int(t[0][2:]) <= 5 else 'B', int(t[0][2:]), int(t[-1][2:])) for i, t in enumerate(d)}
print('makespan', best)
for t in range(1, best - 7):
    row = sorted([typ[i] for i in st if st[i] == t])
    print(t, ' '.join(f'{k}{r}>{w_}' for k, r, w_ in row))
