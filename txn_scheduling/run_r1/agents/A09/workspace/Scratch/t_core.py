import sys, random, time
sys.path.insert(0, '/workspace/Scratch'); sys.path.insert(0, '/app')
from core import Fast
from txn_simulator import Workload
from workloads import *
for wj in (WORKLOAD_1, WORKLOAD_2, WORKLOAD_3):
    w = Workload(wj); f = Fast(w); bad = 0
    seqs = []
    for _ in range(2000):
        s = list(range(w.num_txns)); random.shuffle(s); seqs.append(s)
    for s in seqs:
        if f.cost(s) != w.get_opt_seq_cost(s): bad += 1
    t = time.time(); [f.cost(s) for s in seqs[:500]]; t1 = time.time() - t
    t = time.time(); [w.get_opt_seq_cost(s) for s in seqs[:500]]; t2 = time.time() - t
    print('bad', bad, 'fast us', t1/500*1e6, 'sim us', t2/500*1e6)
