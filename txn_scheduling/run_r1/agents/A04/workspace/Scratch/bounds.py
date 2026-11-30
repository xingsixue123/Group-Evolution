import sys; sys.path.insert(0,'/workspace/Scratch')
from fastsim import *
import numpy as np
def key_bound(wl):
    # per key: writes need distinct slots, read-slot(s) distinct from writes; windows [p, M-L+p]
    best=0
    ops={}
    for t in wl.txns:
        for (o,k,p,L) in t: ops.setdefault(k,[]).append((o,p,L))
    for M in range(1,400):
        ok=True
        for k,lst in ops.items():
            # interval test
            win=[(o,p,M-L+p) for o,p,L in lst]
            pts=sorted(set([a for _,a,_ in win]))
            ends=sorted(set([b for _,_,b in win]))
            for a in pts:
                for b in ends:
                    if b<a: continue
                    nw=sum(1 for o,x,y in win if o=='w' and x>=a and y<=b)
                    nr=1 if any(o=='r' and x>=a and y<=b for o,x,y in win) else 0
                    if nw+nr>b-a+1: ok=False;break
                if not ok: break
            if not ok: break
        if ok: return M
for name,W in (('W1',WORKLOAD_1),('W2',WORKLOAD_2),('W3',WORKLOAD_3)):
    wl=Workload(W); L,D=build(wl); n=len(L)
    m=np.minimum(D,D.T); conf=(D>NEG)
    mp=np.where((D>=1)&(D.T>=1), m, 0)
    np.fill_diagonal(mp,0)
    # MST of mp (Prim) -> lower bound on Hamiltonian path
    inT=[0]; dist=mp[0].astype(float).copy(); used=np.zeros(n,bool); used[0]=True; tot=0
    for _ in range(n-1):
        d=np.where(used,np.inf,dist); j=int(np.argmin(d)); tot+=d[j]; used[j]=True; dist=np.minimum(dist,mp[j])
    print(name,'maxL',max(L),'keybound',key_bound(wl),'pairs conflicting',int(conf.sum()//2),
          'pairs both>=1',int(((D>=1)&(D.T>=1)).sum()//2),'mean m+',round(mp[mp>0].mean(),2) if (mp>0).any() else 0,
          'MST(m+)',tot,'-> bound', 1+tot+max(L)-1 if len(set(L))==1 else None)
