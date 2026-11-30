import sys, random, time, importlib.util
sys.path.insert(0,'/app')
from txn_simulator import Workload; from workloads import *
def load(n,p):
    spec=importlib.util.spec_from_file_location(n,p); m=importlib.util.module_from_spec(spec); spec.loader.exec_module(m); return m
P1=load('p1','/workspace/Pool/P0001/app/initial_program.py'); m=load('m','v3y.py')
w=Workload(WORKLOAD_3); rng=random.Random(int(sys.argv[1]))
txns,nk=P1._compile(w); cost=P1._make_cost(txns,nk)
c,seq=P1._layer_orders(txns,nk,cost,rng,200,time.time()+20)
print('layer',c,flush=True)
D,L=m.dmatrix(w); m._CT['T'],m._CT['nk']=m.compile_ops(w)
b,bs,it=m.lns(seq,D,L,float(sys.argv[2]),rng,**(eval(sys.argv[3]) if len(sys.argv)>3 else {}))
print('lns from layer',b,it,w.get_opt_seq_cost(bs),flush=True)
