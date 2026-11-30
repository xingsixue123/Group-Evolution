import sys, random
sys.path.insert(0,'/app')
from txn_simulator import Workload
from workloads import *
from solver import *
for W_ in [WORKLOAD_1,WORKLOAD_2,WORKLOAD_3]:
    w=Workload(W_); T,nk=compile_workload(w); bad=0
    for _ in range(500):
        s=random.sample(range(100),100)
        if evaluate(T,nk,s)[0]!=w.get_opt_seq_cost(s): bad+=1
    # snapshot resume
    s=random.sample(range(100),100); snaps=[None]*100; full=evaluate(T,nk,s,snaps=snaps)
    W0,A0,M0,S0=snaps[40]; r=evaluate(T,nk,s,40,W0[:],A0[:],M0,S0)
    print('bad',bad, full==r)
