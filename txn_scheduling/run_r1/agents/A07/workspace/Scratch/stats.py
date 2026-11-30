import sys, json, collections
sys.path.insert(0,'/app')
from workloads import WORKLOAD_1, WORKLOAD_2, WORKLOAD_3
from txn_simulator import Workload
for name,W in [('W1',WORKLOAD_1),('W2',WORKLOAD_2),('W3',WORKLOAD_3)]:
    w=Workload(W)
    lens=collections.Counter(len(json.loads(W)[k].split()) for k in json.loads(W))
    wr=collections.Counter(); rd=collections.Counter(); dup=0
    for t in w.txns:
        ks=[k for _,k,_,_ in t]
        if len(set(ks))<len(ks): dup+=1
        for o,k,p,L in t:
            (wr if o=='w' else rd)[k]+=1
    print(name,'lens',lens,'keys',len(set(wr)|set(rd)),'dup-key txns',dup)
    top=sorted(set(wr)|set(rd),key=lambda k:-(wr[k]+rd[k]))[:12]
    print('  top keys (key:w/r):',' '.join(f'{k}:{wr[k]}/{rd[k]}' for k in top))
