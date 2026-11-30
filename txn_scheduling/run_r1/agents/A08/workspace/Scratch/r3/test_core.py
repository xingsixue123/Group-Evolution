import sys, random, time, json
sys.path.insert(0, '/app'); sys.path.insert(0, '/workspace/Scratch/r3')
from txn_simulator import Workload
import workloads as W
from core import Prep
import numpy as np
srcs = [W.WORKLOAD_1, W.WORKLOAD_2, W.WORKLOAD_3]
if len(sys.argv) > 1:  # relabeled workloads json dir
    srcs = json.load(open(sys.argv[1]))
    if isinstance(srcs, dict): srcs = list(srcs.values())
for wi, src in enumerate(srcs):
    w = Workload(src if isinstance(src, str) else json.dumps(src)); P = Prep(w); n = w.num_txns
    bad = 0; seqs = []
    for t in range(500):
        seq = list(range(n)); random.shuffle(seq); seqs.append(seq)
        if P.eval(seq) != w.get_opt_seq_cost(seq): bad += 1
    S = np.array(seqs); mw, ma, M = P.state0(len(seqs)); P.batch_run(mw, ma, M, S)
    ref = np.array([w.get_opt_seq_cost(s) for s in seqs])
    t0 = time.time(); [P.eval(s) for s in seqs[:200]]; te = (time.time()-t0)/200
    t0 = time.time(); [w.get_opt_seq_cost(s) for s in seqs[:200]]; ts = (time.time()-t0)/200
    t0 = time.time(); mw, ma, M = P.state0(len(seqs)); P.batch_run(mw, ma, M, S); tb = (time.time()-t0)/len(seqs)
    print(wi+1, 'py mismatches', bad, 'batch mismatches', int((M != ref).sum()), 'py %.3fms sim %.3fms batch %.3fms' % (te*1e3, ts*1e3, tb*1e3))
