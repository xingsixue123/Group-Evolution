# drive9.py block wi seconds [from=>to ...]   (first-call cap = seconds)
import sys, random, time
sys.path.insert(0,'/app')
from txn_simulator import Workload
from workloads import WORKLOAD_1, WORKLOAD_2, WORKLOAD_3
src=open(sys.argv[1]).read()
for a in sys.argv[4:]:
    f,t=a.split('=>',1); assert f in src, f; src=src.replace(f,t)
g={'random':random,'Workload':Workload,'__name__':'blk'}
exec(src,g)
wi=int(sys.argv[2]); wl=Workload([WORKLOAD_1,WORKLOAD_2,WORKLOAD_3][wi])
g['_T0']=time.time(); g['_TOTAL']=float(sys.argv[3])/0.62
t=time.time(); m,s=g['get_best_schedule'](wl,10)
assert sorted(s)==list(range(wl.num_txns))
print('W%d'%(wi+1), m, '%.0fs'%(time.time()-t), sys.argv[3], ' '.join(sys.argv[4:]), flush=True)
