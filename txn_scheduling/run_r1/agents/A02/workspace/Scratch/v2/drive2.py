# drive2.py block wi budget [from=>to ...]
import sys, random, time
sys.path.insert(0,'/app')
from txn_simulator import Workload
from workloads import WORKLOAD_1, WORKLOAD_2, WORKLOAD_3
src=open(sys.argv[1]).read()
import re; src=re.sub(r"100\.0 \+ 0\.\d+ \* nops", sys.argv[3], src)
for a in sys.argv[4:]:
    f,t=a.split('=>',1); assert f in src, f; src=src.replace(f,t)
g={'random':random,'Workload':Workload,'__name__':'blk'}
exec(src,g)
wi=int(sys.argv[2]); wl=Workload([WORKLOAD_1,WORKLOAD_2,WORKLOAD_3][wi])
t=time.time(); m,s=g['get_best_schedule'](wl,10)
assert sorted(s)==list(range(wl.num_txns))
print('W%d'%(wi+1), m, '%.0fs'%(time.time()-t), ' '.join(sys.argv[4:]), flush=True)
