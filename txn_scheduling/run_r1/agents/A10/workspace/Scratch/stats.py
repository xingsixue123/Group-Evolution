import sys, collections
sys.path.insert(0,'/app')
from txn_simulator import Workload
from workloads import WORKLOAD_1, WORKLOAD_2, WORKLOAD_3
from dagmodel import build
for name,W in [('W1',WORKLOAD_1),('W2',WORKLOAD_2),('W3',WORKLOAD_3)]:
    w=Workload(W); n=w.num_txns
    L,d=build(w)
    print(name,'lens',collections.Counter(L))
    dup=sum(1 for t in w.txns if len(set(k for _,k,_,_ in t))<len(t))
    print(' txns with repeated key',dup)
    ks=collections.defaultdict(lambda:[0,0,[],[]])
    for t in w.txns:
        for (o,k,p,_) in t:
            if o=='w': ks[k][0]+=1; ks[k][2].append(p)
            else: ks[k][1]+=1; ks[k][3].append(p)
    top=sorted(ks.items(),key=lambda x:-x[1][0])[:12]
    for k,(nw,nr,pw,pr) in top:
        print('  key',k,'W',nw,'R',nr,'wpos',min(pw),max(pw),'rpos',(min(pr),max(pr)) if pr else None)
    conf=sum(1 for i in range(n) for j in range(n) if i<j and d[i][j] is not None)
    print(' conflicting pairs',conf,'of',n*(n-1)//2)
    dv=collections.Counter(d[i][j] for i in range(n) for j in range(n) if i!=j and d[i][j] is not None)
    print(' d distribution',sorted(dv.items()))
