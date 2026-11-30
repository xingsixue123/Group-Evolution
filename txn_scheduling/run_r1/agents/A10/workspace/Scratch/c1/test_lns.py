import sys, random; sys.path.insert(0,'/app')
from txn_simulator import Workload; from workloads import *
from lns import *
for W_ in [WORKLOAD_1,WORKLOAD_2,WORKLOAD_3]:
    w=Workload(W_); D,L=dmatrix(w); bad=0
    for _ in range(50):
        s=random.sample(range(100),100)
        if cost_of(s,D,L)!=w.get_opt_seq_cost(s): bad+=1
        t=s.pop(random.randrange(100)); sh,qh,Ra=heads_tails(s,D,L); M=int((sh+qh).max())
        c=scan(t,sh,qh,Ra,D,L)
        for p in random.sample(range(100),5):
            if max(M,int(c[p]))!=w.get_opt_seq_cost(s[:p]+[t]+s[p:]): bad+=1
    print('bad',bad)
