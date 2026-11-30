import sys, random, time
sys.path.insert(0,'/app')
from txn_simulator import Workload
from workloads import WORKLOAD_1, WORKLOAD_2, WORKLOAD_3
from engine import Engine, probe_insert
import numpy as np
for W_ in (WORKLOAD_1,WORKLOAD_2,WORKLOAD_3):
    wl=Workload(W_); E=Engine(wl); n=E.n
    s=random.sample(range(n),n); x=s.pop(random.randrange(n)); P=s[:90]
    ref=[E.cost(P[:r]+[x]+P[r:]) for r in range(len(P)+1)]
    t=time.time(); got=probe_insert(E,P,x)[0]; dt=time.time()-t
    print(list(got)==ref, '%.1f ms'%(dt*1e3))
