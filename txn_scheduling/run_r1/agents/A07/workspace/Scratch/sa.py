import sys, random, math, time
from dmodel import *
def run(W, secs, seed=0):
    random.seed(seed)
    w=Workload(W); D,L=dmatrix(w); n=w.num_txns
    # preds lists for speed: for each v, list of (u,d)
    def evalseq(seq):
        pos=[0]*n
        for i,t in enumerate(seq): pos[t]=i
        s=[0]*n; M=0
        for i,t in enumerate(seq):
            st=1; Dt=[D[u][t] for u in range(n)]
            for j in range(i):
                u=seq[j]; x=s[u]+Dt[u]
                if x>st: st=x
            s[t]=st
            e=st+L[t]-1
            if e>M: M=e
        return M
    seq=list(range(n)); random.shuffle(seq)
    cur=evalseq(seq); best=cur; bestseq=seq[:]
    T0=2.0; t0=time.time(); it=0
    while time.time()-t0<secs:
        it+=1
        frac=(time.time()-t0)/secs; T=T0*(1-frac)+0.05
        i=random.randrange(n); j=random.randrange(n)
        if i==j: continue
        new=seq[:]; t=new.pop(i); new.insert(j,t)
        c=evalseq(new)
        if c<=cur or random.random()<math.exp((cur-c)/T):
            seq=new; cur=c
            if c<best: best=c; bestseq=seq[:]
    return best, it
if __name__=='__main__':
    W={'1':WORKLOAD_1,'2':WORKLOAD_2,'3':WORKLOAD_3}[sys.argv[1]]
    print(run(W,float(sys.argv[2]),int(sys.argv[3])))
