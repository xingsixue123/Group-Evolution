import sys,random; sys.path.insert(0,'/app'); sys.path.insert(0,'.')
from txn_simulator import Workload
from workloads import *
from ht import *
for J in [WORKLOAD_1,WORKLOAD_2,WORKLOAD_3]:
    wl=Workload(J); W,L=wmatrix(wl); bad=0
    for _ in range(100):
        s=random.sample(range(100),100)
        if cost(W,L,s)!=wl.get_opt_seq_cost(s): bad+=1
        x=s[5]; R=[t for t in s if t!=x]; S,T,M0=heads_tails(W,L,R)
        c=insert_costs(W,L,R,S,T,M0,[x])[0]
        for b in random.sample(range(100),5):
            q=R[:b]+[x]+R[b:]
            if c[b]!=wl.get_opt_seq_cost(q): bad+=1
    print('bad',bad)
