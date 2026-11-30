import sys, random, time, importlib.util
sys.path.insert(0,'/app')
from txn_simulator import Workload; from workloads import *
spec=importlib.util.spec_from_file_location('m',sys.argv[1]); m=importlib.util.module_from_spec(spec); spec.loader.exec_module(m)
wl={'1':WORKLOAD_1,'2':WORKLOAD_2,'3':WORKLOAD_3}[sys.argv[2]]; w=Workload(wl)
D,L=m.dmatrix(w); m._CT['T'],m._CT['nk']=m.compile_ops(w)
if hasattr(m,'compile2'): m._CT['C']=m.compile2(m._CT['T'],m._CT['nk'])
rnd=random.Random(int(sys.argv[4])); o=list(range(100)); rnd.shuffle(o)
seq=m.reinsert([],o,D,L,rnd,'greedy')
kw=eval(sys.argv[5]) if len(sys.argv)>5 else {}
b,bs,it=m.lns(seq,D,L,float(sys.argv[3]),rnd,**kw)
assert w.get_opt_seq_cost(bs)==b
print(sys.argv[1:],b,it,m.LOG[-6:],flush=True)
