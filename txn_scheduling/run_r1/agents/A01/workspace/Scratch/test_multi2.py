import sys, random, time
sys.path.insert(0,'/app')
from txn_simulator import Workload
from workloads import WORKLOAD_1, WORKLOAD_2, WORKLOAD_3
from engine import probe_multi
from engine2 import Engine2
import numpy as np
for W_ in (WORKLOAD_1,WORKLOAD_2,WORKLOAD_3):
    wl=Workload(W_); E=Engine2(wl); n=E.n
    for q in (1,5,10):
        s=random.sample(range(n),n); X=s[:q]; P=s[q:]
        t=time.process_time()
        for _ in range(10): a=probe_multi(E,P,X)
        t1=(time.process_time()-t)/10
        t=time.process_time()
        for _ in range(10): b=E.probe_multi(P,X)
        t2=(time.process_time()-t)/10
        print(q,(a[0]==b[0]).all() and (a[1]==b[1]).all(), 'old %.1f ms new %.1f ms'%(t1*1e3,t2*1e3))
