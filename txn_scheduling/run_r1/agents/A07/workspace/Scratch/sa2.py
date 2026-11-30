import sys, random, math, time
from dmodel import *
def run(W, secs, seed, mode):
    random.seed(seed)
    w=Workload(W); D,L=dmatrix(w); n=w.num_txns
    def ev(seq):
        s=[0]*n; M=0; tot=0
        for i,t in enumerate(seq):
            st=1; Dt=[D[u][t] for u in range(n)]
            for j in range(i):
                u=seq[j]; x=s[u]+Dt[u]
                if x>st: st=x
            s[t]=st; e=st+L[t]-1; tot+=e
            if e>M: M=e
        return M, tot
    def f(r): return r[0] + (0.002*r[1]/n if mode else 0)
    seq=list(range(n)); random.shuffle(seq)
    r=ev(seq); cur=f(r); best=r[0]
    t0=time.time()
    while time.time()-t0<secs:
        frac=(time.time()-t0)/secs; T=2.0*(1-frac)+0.05
        i=random.randrange(n); j=random.randrange(n)
        if i==j: continue
        new=seq[:]; t=new.pop(i); new.insert(j,t)
        r=ev(new); c=f(r)
        if c<=cur or random.random()<math.exp((cur-c)/T):
            seq=new; cur=c
            if r[0]<best: best=r[0]
    return best
W={'1':WORKLOAD_1,'3':WORKLOAD_3}[sys.argv[1]]
print(sys.argv[1:], run(W,float(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4])))
