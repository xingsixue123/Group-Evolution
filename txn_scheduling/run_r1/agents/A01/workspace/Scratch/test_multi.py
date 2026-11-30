import sys, random, time
sys.path.insert(0,'/app')
from txn_simulator import Workload
from workloads import WORKLOAD_1, WORKLOAD_2, WORKLOAD_3
from engine import Engine, probe_insert, probe_multi
import numpy as np
for W_ in (WORKLOAD_1,WORKLOAD_2,WORKLOAD_3):
    wl=Workload(W_); E=Engine(wl); n=E.n
    s=random.sample(range(n),n); X=s[:10]; P=s[10:]
    t=time.time(); ref=[probe_insert(E,P,x) for x in X]; t1=time.time()-t
    t=time.time(); ms,se=probe_multi(E,P,X); t2=time.time()-t
    ok=all((ms[a]==ref[a][0]).all() and (se[a]==ref[a][1]).all() for a in range(10))
    print(ok, 'single x10 %.1f ms, multi %.1f ms'%(t1*1e3,t2*1e3))
