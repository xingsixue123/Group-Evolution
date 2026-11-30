# time-space tabu with dynamic pair weights (breakout)
import sys, random, time
import numpy as np
from tspace import starts, order_from_starts
from fasteval import *
from delta import delta_matrix

class TSW:
    def __init__(self, D, conf, L, M, s0, rnd, wmode=1):
        self.n=len(L); self.D=D; self.conf=conf; self.L=np.array(L); self.rnd=rnd
        self.W = conf.astype(np.int64)  # pair weights
        self.wmode=wmode
        self.set_M(M, s0)
    def set_M(self, M, s0):
        self.M=M; self.smax=M-self.L+1; self.V=V=int(self.smax.max()); self.vals=np.arange(1,V+1)
        self.s=np.minimum(np.array(s0), self.smax); self.big=(self.vals[None,:]>self.smax[:,None])*10**9
        self.recompute()
    def bad(self, j, sj):
        lo=sj-self.D[:,j]; hi=sj+self.D[j,:]; v=self.vals[None,:]
        return (v>lo[:,None])&(v<hi[:,None])&self.conf[:,j][:,None]
    def recompute(self):
        P=np.zeros((self.n,self.V),dtype=np.int64)
        for j in range(self.n): P+=self.bad(j,self.s[j])*self.W[:,j][:,None]
        self.P=P
    def cur(self): return self.P[np.arange(self.n), self.s-1]
    def move(self,i,v):
        w=self.W[:,i][:,None]
        self.P-=self.bad(i,self.s[i])*w; self.s[i]=v; self.P+=self.bad(i,v)*w
    def violated_pairs(self):
        s=self.s; d=s[None,:]-s[:,None]   # d[i,j]=s_j-s_i
        ok=(d>=self.D)|((-d)>=self.D.T)
        return np.argwhere(np.triu(self.conf & ~ok, 1))
    def bump(self):
        vp=self.violated_pairs()
        for i,j in vp:
            self.W[i,j]+=1; self.W[j,i]+=1
            # P rows: pair (i,j) contributes W[i,j]*bad
            self.P[i]+=self.bad(j,self.s[j])[i]; self.P[j]+=self.bad(i,self.s[i])[j]
    def run(self, t_end, maxit=10**12):
        n=self.n; rnd=self.rnd; tabu=np.zeros((n,self.V),dtype=np.int64); it=0
        while it<maxit:
            c=self.cur(); confl=np.nonzero(c>0)[0]
            if len(confl)==0: return True, it
            it+=1
            if it%64==0 and time.time()>t_end: return False, it
            sub=self.P[confl]+self.big[confl]-c[confl][:,None]
            cand=np.where(tabu[confl]>it, 10**12, sub)
            cand[np.arange(len(confl)), self.s[confl]-1]=10**12
            m=cand.min()
            if self.wmode and m>0:
                self.bump(); continue
            idx=np.argwhere(cand==m); a,b=idx[rnd.randrange(len(idx))]
            i=confl[a]; tabu[i,self.s[i]-1]=it+10+rnd.randrange(10)+int(0.6*len(confl))
            self.move(i,b+1)
        return False, it

def squeeze(T,nk,wl,secs,seed,wmode):
    n=len(T); Dm=delta_matrix(T,n); conf=Dm>-10**6; D=np.where(conf,Dm,0); L=[t[0] for t in T]
    rnd=random.Random(seed); seq=list(range(n)); rnd.shuffle(seq)
    M=cost(T,nk,seq); ts=TSW(D,conf,L,M,starts(T,nk,seq),rnd,wmode); t_end=time.time()+secs; t0=time.time()
    best=M; log=[]
    while time.time()<t_end:
        ts.set_M(best-1, ts.s)
        ok,it=ts.run(t_end)
        if not ok: break
        order=order_from_starts(ts.s,D,conf); real=cost(T,nk,order)
        best=min(best-1,real) if real<=best-1 else best-1
        log.append((best,round(time.time()-t0)))
        if real>best: print('WARN real',real,'>M',best)
    return best, log
if __name__=='__main__':
    wi,secs,seed,wmode=int(sys.argv[1]),float(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4])
    wl=Workload([WORKLOAD_1,WORKLOAD_2,WORKLOAD_3][wi]); T,nk=compile_wl(wl)
    b,log=squeeze(T,nk,wl,secs,seed,wmode)
    print('W%d wmode %d seed %d best %d'%(wi+1,wmode,seed,b), [x for x in log if x[0]<=158])
