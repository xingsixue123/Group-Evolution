import sys; sys.path.insert(0,'/app'); sys.path.insert(0,'.')
import numpy as np
from txn_simulator import Workload
from workloads import *
from sa import *
name,ev,seed,T0,T1=sys.argv[1],int(float(sys.argv[2])),int(sys.argv[3]),float(sys.argv[4]),float(sys.argv[5])
J={'W1':WORKLOAD_1,'W2':WORKLOAD_2,'W3':WORKLOAD_3}[name]
wl=Workload(J); C=pack(compile_np(wl)); rng=np.random.default_rng(seed)
b,s,it=anneal(C,rng.permutation(wl.num_txns),0,T0,T1,rng,maxevals=ev)
print(name,ev,seed,T0,T1,'best',b,flush=True)
