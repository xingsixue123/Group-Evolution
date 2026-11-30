import sys; sys.path.insert(0,'/app'); sys.path.insert(0,'.')
import numpy as np
from txn_simulator import Workload
from workloads import *
from sa import *
for name,J in [('W1',WORKLOAD_1),('W3',WORKLOAD_3)]:
    wl=Workload(J); C=compile_np(wl); rng=np.random.default_rng(1)
    b,s,it=anneal(C,rng.permutation(100),40,3,0.1,rng)
    cand=make_moves(s,4000,rng,100,(1,0,0))
    c=batch_cost(C,cand)
    print(name,b,'delta<0',np.mean(c<b),'=0',np.mean(c==b),'+1',np.mean(c==b+1),'+2',np.mean(c==b+2),'>2',np.mean(c>b+2))
