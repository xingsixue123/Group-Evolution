# usage: exp.py block.py workload secs seed [key=val ...]   (CPU-time budget)
import sys, time, random, importlib.util, json
sys.path.insert(0,'/app')
from txn_simulator import Workload
from workloads import WORKLOAD_1, WORKLOAD_2, WORKLOAD_3
spec=importlib.util.spec_from_file_location('cand', sys.argv[1]); ip=importlib.util.module_from_spec(spec); spec.loader.exec_module(ip)
W={'1':WORKLOAD_1,'2':WORKLOAD_2,'3':WORKLOAD_3}[sys.argv[2]]
kw={}
for a in sys.argv[5:]:
    k,v=a.split('='); kw[k]=json.loads(v)
wl=Workload(W); E=ip._Engine(wl); log=[]
seq=ip._alns(E, float(sys.argv[3]), random.Random(int(sys.argv[4])), E.lower_bound(), clock=time.process_time, log=log, **kw)
print('best', wl.get_opt_seq_cost(seq), 'log', log)
