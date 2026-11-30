import sys, random, time
sys.path.insert(0,'/app'); sys.path.insert(0,'/workspace/Scratch')
import numpy as np
from tspace import starts, order_from_starts
from tspace2 import TSW
from fasteval import *
from delta import delta_matrix
sa_secs=float(sys.argv[1]); ts_secs=float(sys.argv[2]); seed=int(sys.argv[3]); wmode=int(sys.argv[4])
src=open('/workspace/Scratch/cand/block.py').read()
g={'random':random,'Workload':Workload}; exec(src,g)
wl=Workload(WORKLOAD_1); Tb,nkb=g['_compile'](wl); g['_RATE']=sa_secs/sum(len(o) for _,o in Tb)
m,s=g['get_best_schedule'](wl,10); print('SA',m,flush=True)
T,nk=compile_wl(wl); n=100
Dm=delta_matrix(T,n); conf=Dm>-10**6; D=np.where(conf,Dm,0); L=[t[0] for t in T]
rnd=random.Random(seed); best=m; ts=TSW(D,conf,L,m,starts(T,nk,s),rnd,wmode); t_end=time.time()+ts_secs; t0=time.time()
while time.time()<t_end:
    ts.set_M(best-1, ts.s); ok,it=ts.run(t_end)
    if not ok: break
    real=cost(T,nk,order_from_starts(ts.s,D,conf)); best=best-1; print(' ts',best,real,round(time.time()-t0),flush=True)
print('final SA',m,'-> TS',best)
