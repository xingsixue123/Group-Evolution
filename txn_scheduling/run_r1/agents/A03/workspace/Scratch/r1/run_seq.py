import sys,random; sys.path.insert(0,'/app'); sys.path.insert(0,'.')
from txn_simulator import Workload
from workloads import *
from seqsa import *
name,ev,seed,T0,T1=sys.argv[1],int(float(sys.argv[2])),int(sys.argv[3]),float(sys.argv[4]),float(sys.argv[5])
J={'W1':WORKLOAD_1,'W2':WORKLOAD_2,'W3':WORKLOAD_3}[name]
wl=Workload(J); T,K=compile_py(wl); rnd=random.Random(seed)
for _ in range(20):
    s=list(range(100)); rnd.shuffle(s); assert full_cost(T,K,s)==wl.get_opt_seq_cost(s)
s0=list(range(100)); rnd.shuffle(s0)
import time; t0=time.time()
b,s,it=seq_anneal(T,K,s0,0,T0,T1,rnd,maxevals=ev)
print(name,ev,seed,T0,T1,'best',b,'check',wl.get_opt_seq_cost(s),'evals/s',int(it/(time.time()-t0)),flush=True)
