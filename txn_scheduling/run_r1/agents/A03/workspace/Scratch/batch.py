import numpy as np, time, random
from fast import *
def build(T,K):
    n=len(T); m=max(len(r)+len(w) for r,w,_ in T)
    KI=np.full((n,m),K,dtype=np.int64)  # K = dummy key
    P=np.zeros((n,m),dtype=np.int64); ISW=np.zeros((n,m),dtype=bool); Ln=np.array([t[2] for t in T])
    for j,(r,w,_) in enumerate(T):
        ops=[(k,p,False) for k,p in r]+[(k,p,True) for k,p in w]
        for c,(k,p,isw) in enumerate(ops): KI[j,c]=k; P[j,c]=p; ISW[j,c]=isw
    return KI,P,ISW,Ln
def batch_cost(KI,P,ISW,Ln,K,seqs):
    B,n=seqs.shape; NEG=-10**6
    mw=np.full((B,K+1),NEG); ma=np.full((B,K+1),NEG); M=np.zeros(B,dtype=np.int64)
    rows=np.arange(B)[:,None]
    for k in range(n):
        j=seqs[:,k]; ki=KI[j]; p=P[j]; isw=ISW[j]
        base=np.where(isw, ma[rows,ki], mw[rows,ki])
        base[ki==K]=NEG
        s=np.maximum(1,(base+2-p).max(1))
        t=s[:,None]+p-1
        t=np.where(ki==K,NEG,t)
        np.maximum.at(ma,(np.broadcast_to(rows,ki.shape),ki),t)  # slow? 
        tw=np.where(isw,t,NEG)
        np.maximum.at(mw,(np.broadcast_to(rows,ki.shape),ki),tw)
        M=np.maximum(M,s+Ln[j]-1)
    return M
if __name__=='__main__':
    wl=Workload(WL['W1']); T,K=compile_wl(wl); n=len(T)
    KI,P,ISW,Ln=build(T,K)
    B=1000; seqs=np.array([random.sample(range(n),n) for _ in range(B)])
    t0=time.time(); M=batch_cost(KI,P,ISW,Ln,K,seqs); dt=time.time()-t0
    ok=all(M[b]==cost(T,K,list(seqs[b])) for b in range(50))
    print('batch',B,dt,'per eval us',dt/B*1e6,ok)
