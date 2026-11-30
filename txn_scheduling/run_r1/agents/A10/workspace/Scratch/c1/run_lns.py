import sys, random; sys.path.insert(0,'/app')
from txn_simulator import Workload; from workloads import *
from lns import *
wl={'1':WORKLOAD_1,'2':WORKLOAD_2,'3':WORKLOAD_3}[sys.argv[1]]
secs=float(sys.argv[2]); seed=int(sys.argv[3]); kw=eval(sys.argv[4]) if len(sys.argv)>4 else {}
w=Workload(wl); D,L=dmatrix(w); rnd=random.Random(seed)
seq=list(range(100)); rnd.shuffle(seq)
b,bs,it=lns(seq,D,L,secs,rnd,**kw)
assert w.get_opt_seq_cost(bs)==b
print(sys.argv[1:],b,it,flush=True)
