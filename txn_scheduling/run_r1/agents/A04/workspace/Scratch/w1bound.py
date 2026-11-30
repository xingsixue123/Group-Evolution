import sys; sys.path.insert(0,'.')
from fastsim import *
import numpy as np, random
wl=Workload(WORKLOAD_1); L,D=build(wl); n=100
both=(D>=1)&(D.T>=1); m=np.where(both,np.minimum(D,D.T),0)
print('m value counts', {int(v):int((m==v).sum()//2) for v in np.unique(m)})
bestb=0
rng=random.Random(0)
for trial in range(300):
    order=list(range(n)); rng.shuffle(order); C=[]
    for v in order:
        if all(both[v,u] for u in C): C.append(v)
    C=np.array(C); sub=m[np.ix_(C,C)].astype(float); np.fill_diagonal(sub,np.inf)
    s=np.sort(sub,axis=1); m1=s[:,0]; m2=s[:,1]
    b1=m1.sum()-m1.max()
    b2=np.ceil(((m1+m2).sum()-m2.max()-m2.max())/2)  # path: endpoints have degree 1
    b=max(b1,b2)
    if b>bestb: bestb=b; print('clique',len(C),'path bound',b,'-> M >=',1+b+15)
