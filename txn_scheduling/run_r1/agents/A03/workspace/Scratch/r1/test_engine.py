import sys, random, time, json
sys.path.insert(0,'/app'); sys.path.insert(0,'.')
import numpy as np
from txn_simulator import Workload
from workloads import WORKLOAD_1, WORKLOAD_2, WORKLOAD_3
from engine import *
def relabel(J, seed):
    rnd=random.Random(seed); d=list(json.loads(J).values()); rnd.shuffle(d)
    keys=set(op.split('-')[1] for t in d for op in t.split() if op!='*')
    kl=list(keys); perm=kl[:]; rnd.shuffle(perm); mp=dict(zip(kl,perm))
    out={}
    for i,t in enumerate(d):
        out['txn%d'%i]=' '.join(op if op=='*' else op.split('-')[0]+'-'+mp[op.split('-')[1]] for op in t.split())
    return json.dumps(out)
for J in [WORKLOAD_1,WORKLOAD_2,WORKLOAD_3, relabel(WORKLOAD_1,1), relabel(WORKLOAD_2,2), relabel(WORKLOAD_3,3)]:
    wl=Workload(J); C=compile_np(wl); n=wl.num_txns
    seqs=np.array([random.sample(range(n),n) for _ in range(300)])
    M=batch_cost(C,seqs)
    bad=sum(int(M[b])!=wl.get_opt_seq_cost(list(map(int,seqs[b]))) for b in range(300))
    for B in [1,16,64,256]:
        s=seqs[:B]; t0=time.time(); 
        for _ in range(5): batch_cost(C,s)
        dt=(time.time()-t0)/5
        print(' B',B,'us/eval',round(dt/B*1e6,1), end=';')
    print(' mismatches',bad, 'K',C['K'],'m',C['m'])
