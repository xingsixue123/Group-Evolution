import sys, random, importlib.util, collections
sys.path.insert(0,'/app')
from txn_simulator import Workload; from workloads import *
spec=importlib.util.spec_from_file_location('m','v3y.py'); m=importlib.util.module_from_spec(spec); spec.loader.exec_module(m)
w=Workload(WORKLOAD_3); D,L=m.dmatrix(w); m._CT['T'],m._CT['nk']=m.compile_ops(w)
rnd=random.Random(int(sys.argv[1])); o=list(range(100)); rnd.shuffle(o)
seq=m.reinsert([],o,D,L,rnd,'greedy'); b,bs,it=m.lns(seq,D,L,float(sys.argv[2]),rnd)
s,q,Ra=m.heads_tails(bs,D,L)
print('M',b)
rows=collections.defaultdict(list)
for idx,t in enumerate(bs):
    tx=w.txns[t]; x=tx[0][1]; y=tx[1][1]; typ='A' if int(x)<=5 else 'B'
    rows[int(s[idx])].append('%s%s>%s'%(typ,x,y))
for st in sorted(rows): print(st, ' '.join(sorted(rows[st])))
import json; json.dump([int(x) for x in bs],open('w3_best_%d.json'%b,'w'))
