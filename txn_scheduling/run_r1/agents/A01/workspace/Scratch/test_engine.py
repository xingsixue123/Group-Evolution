import sys, random, time
sys.path.insert(0,'/app')
from txn_simulator import Workload
from workloads import WORKLOAD_1, WORKLOAD_2, WORKLOAD_3
from engine import Engine
import numpy as np
for W_ in (WORKLOAD_1,WORKLOAD_2,WORKLOAD_3):
    wl=Workload(W_); E=Engine(wl); n=E.n; bad=0
    seqs=[]
    for _ in range(300):
        s=list(range(n)); random.shuffle(s); s=s[:random.randint(1,n)]
        if wl.get_opt_seq_cost(s)!=E.cost(s): bad+=1
    full=[random.sample(range(n),n) for _ in range(100)]
    ref=[wl.get_opt_seq_cost(s) for s in full]
    bc=E.batch_cost(np.array(full))
    print('py mismatches',bad,'batch mismatches',sum(a!=b for a,b in zip(ref,bc)))
    t=time.time(); [E.cost(s) for s in full]; tp=(time.time()-t)/100
    t=time.time(); E.batch_cost(np.array(full)); tb=(time.time()-t)/100
    t=time.time(); [wl.get_opt_seq_cost(s) for s in full]; to=(time.time()-t)/100
    print(' per eval: orig %.0fus py %.0fus batch %.0fus'%(to*1e6,tp*1e6,tb*1e6))
