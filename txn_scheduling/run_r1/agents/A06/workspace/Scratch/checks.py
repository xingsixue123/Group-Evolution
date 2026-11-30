import sys, random, itertools, numpy as np
sys.path.insert(0,'/workspace/Scratch'); sys.path.insert(0,'/app')
from clean import parse, clean_cost
from pair import dmat, hungarian, NEG
import workloads
from txn_simulator import Workload
# hungarian vs brute force
random.seed(0)
for t in range(30):
    n=random.randint(2,6); C=[[random.randint(-3,9) for _ in range(n)] for _ in range(n)]
    bf=min(sum(C[i][p[i]] for i in range(n)) for p in itertools.permutations(range(n)))
    assert abs(hungarian(C)-bf)<1e-9
print('hungarian ok')
# clean vs simulator on locally-improved orders, and pairwise-d formula
for name in ('WORKLOAD_1','WORKLOAD_2','WORKLOAD_3'):
    W=getattr(workloads,name); tx=parse(W); wl=Workload(W); D=dmat(tx); n=100; bad=0; badd=0
    p=list(range(n)); random.shuffle(p); c=clean_cost(tx,p)
    for it in range(3000):
        q=p[:]; x=q.pop(random.randrange(n)); q.insert(random.randrange(n),x)
        cq=clean_cost(tx,q)
        if cq<=c: p,c=q,cq
        if it%30==0:
            if wl.get_opt_seq_cost(p)!=c: bad+=1
            s=[]
            for j in range(n):
                v=0
                for i in range(j):
                    if D[p[i],p[j]]>NEG: v=max(v,s[i]+D[p[i],p[j]])
                s.append(v)
            if max(s[j]+tx[p[j]][0] for j in range(n))!=c: badd+=1
    print(name,'final',c,'sim mismatches',bad,'pairwise-formula mismatches',badd)
