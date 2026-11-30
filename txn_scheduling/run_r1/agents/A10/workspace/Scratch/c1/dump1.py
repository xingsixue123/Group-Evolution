import sys, random, importlib.util, collections, json
sys.path.insert(0,'/app')
from txn_simulator import Workload; from workloads import *
spec=importlib.util.spec_from_file_location('m','v3x.py'); m=importlib.util.module_from_spec(spec); spec.loader.exec_module(m)
w=Workload(WORKLOAD_1); D,L=m.dmatrix(w); m._CT['T'],m._CT['nk']=m.compile_ops(w)
rnd=random.Random(int(sys.argv[1])); o=list(range(100)); rnd.shuffle(o)
seq=m.reinsert([],o,D,L,rnd,'greedy'); b,bs,it=m.lns(seq,D,L,float(sys.argv[2]),rnd,accept='sa',T0=0.5,T1=0.05)
json.dump([int(x) for x in bs],open('w1_best_%d_%s.json'%(b,sys.argv[1]),'w'))
s,q,Ra=m.heads_tails(bs,D,L)
print('M',b,'crit',int(((s+q)==b).sum()))
gaps=[int(s[i+1]-s[i]) for i in range(99)]
print('gaps',collections.Counter(gaps))
dc=[int(D[bs[i],bs[i+1]]) for i in range(99)]
print('consec d',collections.Counter(dc),'sum',sum(dc))
print('binding gap>d count',sum(1 for g,d in zip(gaps,dc) if g>max(d,0)))
