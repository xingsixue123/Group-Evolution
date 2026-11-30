import sys,random,time; sys.path.insert(0,'/app'); sys.path.insert(0,'.')
from txn_simulator import Workload
from workloads import *
from ig import *
from win import *
name,cpu,seed,k=sys.argv[1],float(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4])
J={'W1':WORKLOAD_1,'W2':WORKLOAD_2,'W3':WORKLOAD_3}[name]
wl=Workload(J); W,L=wmatrix(wl); rnd=random.Random(seed)
b,s,it=ig(W,L,cpu,rnd,1.0,0.1,clock=time.process_time)
print(name,'IG',b,'iters',it,flush=True)
t=time.process_time()
for sweep in range(6):
    c,s,imp=window_sweep(W,L,s,k,rnd)
    print(' sweep',sweep,'cost',c,'improved',imp,'cpu',round(time.process_time()-t,1),flush=True)
print('check',wl.get_opt_seq_cost(s))
