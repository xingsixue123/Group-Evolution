import sys, random, time, importlib.util
sys.path.insert(0,'/app')
spec=importlib.util.spec_from_file_location('p6','/workspace/Pool/P0006/app/initial_program.py'); p6=importlib.util.module_from_spec(spec); spec.loader.exec_module(p6)
p6.time.time=time.process_time
from txn_simulator import Workload
from workloads import WORKLOAD_1
wl=Workload(WORKLOAD_1); D,L,lb=p6._delay_matrix(wl)
rng=random.Random(int(sys.argv[1])); per=float(sys.argv[2]); R=int(sys.argv[3])
import pickle
for r in range(R):
    seq=p6._construct(D,L,100,rng); cur=p6._makespan(D,L,seq)
    c,s=p6._iterated_greedy(D,L,seq,cur,time.process_time()+per,rng,4,10,0.35,0)
    print(r,c,wl.get_opt_seq_cost(s),s,flush=True)
