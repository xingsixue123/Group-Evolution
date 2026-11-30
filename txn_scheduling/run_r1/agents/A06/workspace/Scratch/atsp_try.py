import sys, random, numpy as np, time
sys.path.insert(0,'/workspace/Scratch'); sys.path.insert(0,'/app')
from clean import parse, clean_cost
from pair import dmat
from workloads import WORKLOAD_1
tx=parse(WORKLOAD_1); D=dmat(tx); n=100
def pathsum(p): return sum(D[p[k],p[k+1]] for k in range(n-1))
def oropt(p):
    # relocate segments of len 1..3 to best position by path sum, first-improvement
    improved=True
    while improved:
        improved=False
        for L in (1,2,3):
            for i in range(n-L+1):
                seg=p[i:i+L]; rest=p[:i]+p[i+L:]
                base=pathsum(p)
                best=base; bp=None
                for j in range(len(rest)+1):
                    q=rest[:j]+seg+rest[j:]
                    c=pathsum(q)
                    if c<best: best=c; bp=q
                if bp: p=bp; improved=True
    return p
random.seed(1)
res=[]
for r in range(4):
    p=list(range(n)); random.shuffle(p)
    t=time.time(); p=oropt(p)
    res.append((pathsum(p), clean_cost(tx,p)))
    print('pathsum',pathsum(p),'true',clean_cost(tx,p), round(time.time()-t,1),'s',flush=True)
