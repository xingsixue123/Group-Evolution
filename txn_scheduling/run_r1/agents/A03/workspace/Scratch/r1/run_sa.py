import sys; sys.path.insert(0,'/app'); sys.path.insert(0,'.')
import numpy as np
from txn_simulator import Workload
from workloads import *
from sa import *
name,secs,seed,T0,T1=sys.argv[1],float(sys.argv[2]),int(sys.argv[3]),float(sys.argv[4]),float(sys.argv[5])
J={'W1':WORKLOAD_1,'W2':WORKLOAD_2,'W3':WORKLOAD_3}[name]
wl=Workload(J); C=compile_np(wl); rng=np.random.default_rng(seed)
seq0=rng.permutation(wl.num_txns)
b,s,it=anneal(C,seq0,secs,T0,T1,rng)
print(name,secs,seed,T0,T1,'best',b,'check',wl.get_opt_seq_cost(list(map(int,s))),'evals',it,flush=True)
