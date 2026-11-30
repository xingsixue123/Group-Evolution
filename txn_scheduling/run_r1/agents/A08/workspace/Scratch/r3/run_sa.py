import sys, random, time, json
sys.path.insert(0, '/app'); sys.path.insert(0, '/workspace/Scratch/r3')
from txn_simulator import Workload
import workloads as W
from core import Prep
from sa import anneal
wi, seed, T = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3])
lam = float(sys.argv[4]); t0_, t1_ = float(sys.argv[5]), float(sys.argv[6])
w = Workload([W.WORKLOAD_1, W.WORKLOAD_2, W.WORKLOAD_3][wi]); P = Prep(w)
rng = random.Random(seed)
seq = list(range(w.num_txns)); rng.shuffle(seq)
best, it, acc = anneal(P, seq, T, rng, lam=lam, temp0=t0_, temp1=t1_)
print('W%d seed %d lam %g T %g-%g: best %d (sim %d) iters %d acc %d' % (wi+1, seed, lam, t0_, t1_, best[0], w.get_opt_seq_cost(best[2]), it, acc), flush=True)
json.dump(best[2], open('/workspace/Scratch/r3/sa_w%d_%d_%g.json' % (wi+1, seed, lam), 'w'))
