import sys, random, time
sys.path.insert(0, '/workspace/Scratch'); sys.path.insert(0, '/app')
from core import Fast, Batch
from txn_simulator import Workload
from workloads import *
import numpy as np
for wj in (WORKLOAD_1, WORKLOAD_2, WORKLOAD_3):
    w = Workload(wj); f = Fast(w); b = Batch(f); bad = 0; tt = 0
    for _ in range(20):
        s = list(range(w.num_txns)); random.shuffle(s); x = s.pop()
        t = time.time(); mk = b.insert_scan(s, x); tt += time.time() - t
        ref = [f.cost(s[:i] + [x] + s[i:]) for i in range(len(s) + 1)]
        bad += int((np.array(ref) != mk).sum())
    print('bad', bad, 'ms per scan', tt / 20 * 1000)
