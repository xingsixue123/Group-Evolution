import sys,random,time; sys.path.insert(0,'/app'); sys.path.insert(0,'.')
from txn_simulator import Workload
from workloads import *
from ig import *
name,cpu,seed,T0,T1=sys.argv[1],float(sys.argv[2]),int(sys.argv[3]),float(sys.argv[4]),float(sys.argv[5])
J={'W1':WORKLOAD_1,'W2':WORKLOAD_2,'W3':WORKLOAD_3}[name]
wl=Workload(J); W,L=wmatrix(wl); rnd=random.Random(seed)
b,s,it=ig(W,L,cpu,rnd,T0,T1,clock=time.process_time)
print(name,cpu,seed,T0,T1,'best',b,'check',wl.get_opt_seq_cost(s),'iters',it,s if name=='W3' else '',flush=True)
