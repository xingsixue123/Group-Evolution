# drive.py block.py workload_idx seconds [repl_from=repl_to ...]
import sys, random, time
sys.path.insert(0,'/app')
from txn_simulator import Workload
from workloads import WORKLOAD_1, WORKLOAD_2, WORKLOAD_3
src=open(sys.argv[1]).read()
for a in sys.argv[4:]:
    f,t=a.split('=>',1); assert f in src, f; src=src.replace(f,t)
wi=int(sys.argv[2]); secs=float(sys.argv[3])
g={'random':random,'Workload':Workload}
exec(src,g)
wl=Workload([WORKLOAD_1,WORKLOAD_2,WORKLOAD_3][wi])
T,nk=g['_compile'](wl); nops=sum(len(o) for _,o in T)
g['_RATE']=secs/nops
t=time.time(); m,s=g['get_best_schedule'](wl,10)
assert sorted(s)==list(range(wl.num_txns))
print('W%d'%(wi+1), m, wl.get_opt_seq_cost(s), '%.1fs'%(time.time()-t), ' '.join(sys.argv[4:]))
