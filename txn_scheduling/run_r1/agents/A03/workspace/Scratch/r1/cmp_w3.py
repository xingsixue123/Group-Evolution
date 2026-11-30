import sys,random,time; sys.path.insert(0,'/app'); sys.path.insert(0,'.')
import numpy as np
from txn_simulator import Workload
from workloads import *
from seqsa import *
from sa import anneal
from engine import compile_np
from engine2 import pack
mode,cpu,seed,T0,T1=sys.argv[1],float(sys.argv[2]),int(sys.argv[3]),float(sys.argv[4]),float(sys.argv[5])
wl=Workload(WORKLOAD_3)
if mode=='seq':
    T,K=compile_py(wl); rnd=random.Random(seed); s0=list(range(100)); rnd.shuffle(s0)
    b,s,it=seq_anneal(T,K,s0,cpu,T0,T1,rnd,clock=time.process_time)
else:
    import sa; sa.time.time=time.process_time
    C=pack(compile_np(wl)); rng=np.random.default_rng(seed)
    b,s,it=anneal(C,rng.permutation(100),cpu,T0,T1,rng)
print('W3',mode,cpu,seed,T0,T1,'best',b,'check',wl.get_opt_seq_cost(list(map(int,s))),'evals',it,flush=True)
