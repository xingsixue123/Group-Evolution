import sys, random, time, importlib.util
sys.path.insert(0,'/app')
from txn_simulator import Workload
from workloads import WORKLOAD_1, WORKLOAD_2, WORKLOAD_3
import numpy as np
from lagengine import Lag
spec=importlib.util.spec_from_file_location('cand','/workspace/Cands/block_v4.py'); ip=importlib.util.module_from_spec(spec); spec.loader.exec_module(ip)
rng=random.Random(2)
for W_ in (WORKLOAD_1,WORKLOAD_2,WORKLOAD_3):
    wl=Workload(W_); E=ip._Engine(wl); G=Lag(E); n=E.n; bad=0
    for _ in range(50):
        o=rng.sample(range(n),rng.randint(1,n)); s,tl,ms=G.heads_tails(np.array(o))
        if ms!=E.cost2(o)[0]: bad+=1
        q=rng.randint(1,10); X=rng.sample([x for x in range(n) if x not in o] or [0], 0) 
    for _ in range(20):
        perm=rng.sample(range(n),n); q=rng.randint(1,10); X=perm[:q]; o=perm[q:q+rng.randint(0,n-q)]
        s,tl,ms=G.heads_tails(np.array(o,dtype=np.int64))
        c,th,H=G.probe(np.array(o,dtype=np.int64),s,tl,ms,X)
        for a in range(q):
            for p in range(len(o)+1):
                if c[a,p]!=E.cost2(o[:p]+[X[a]]+o[p:])[0]: bad+=1
    o=np.array(rng.sample(range(n),90)); X=list(set(range(n))-set(o))
    t=time.process_time()
    for _ in range(50): s,tl,ms=G.heads_tails(o)
    t1=(time.process_time()-t)/50
    t=time.process_time()
    for _ in range(50): G.probe(o,s,tl,ms,X)
    t2=(time.process_time()-t)/50
    print('bad',bad,'heads_tails %.2f ms, probe(10) %.3f ms'%(t1*1e3,t2*1e3))
