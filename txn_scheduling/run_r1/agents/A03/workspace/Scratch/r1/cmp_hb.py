import sys,random,time; sys.path.insert(0,'/app'); sys.path.insert(0,'.')
import numpy as np
from txn_simulator import Workload
from workloads import *
from engine import compile_np
from engine2 import pack
from hb import heatbath
name,cpu,seed,T0,T1,sw=sys.argv[1],float(sys.argv[2]),int(sys.argv[3]),float(sys.argv[4]),float(sys.argv[5]),int(sys.argv[6])
J={'W1':WORKLOAD_1,'W2':WORKLOAD_2,'W3':WORKLOAD_3}[name]
wl=Workload(J); C=pack(compile_np(wl)); rng=np.random.default_rng(seed)
b,s,it=heatbath(C,rng.permutation(100),cpu,T0,T1,rng,clock=time.process_time,swaps=bool(sw))
print(name,'hb',cpu,seed,T0,T1,sw,'best',b,'check',wl.get_opt_seq_cost(list(map(int,s))),'evals',it,flush=True)
