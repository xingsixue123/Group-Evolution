import sys, random, time, importlib.util
sys.path.insert(0,'/app')
spec=importlib.util.spec_from_file_location('p6','/workspace/Pool/P0006/app/initial_program.py'); p6=importlib.util.module_from_spec(spec); spec.loader.exec_module(p6)
from txn_simulator import Workload
from workloads import WORKLOAD_3
from collections import Counter
wl=Workload(WORKLOAD_3); D,L,lb=p6._delay_matrix(wl)
rng=random.Random(int(sys.argv[1])); per=float(sys.argv[2]); R=int(sys.argv[3])
cnt=Counter(); best=None
for r in range(R):
    seq=p6._construct(D,L,100,rng); cur=p6._makespan(D,L,seq)
    c,s=p6._iterated_greedy(D,L,seq,cur,time.time()+per,rng,4,10,0.35,0)
    cnt[c]+=1
    if best is None or c<best[0]: best=(c,s)
    print(r,c,dict(sorted(cnt.items())),flush=True)
print('BEST',best[0],wl.get_opt_seq_cost(best[1]),best[1])
