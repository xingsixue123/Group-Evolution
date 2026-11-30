import random, math, sys
import numpy as np
from model import *
def true_cost(L,Wn,seq):
    n=len(seq); st=np.zeros(n); M=0
    s=np.empty(n)
    for k,j in enumerate(seq):
        if k==0: v=1
        else:
            v=max(1,(s[:k]+Wn[seq[:k],j]).max())
        s[k]=v; M=max(M,v+L[j]-1)
    return int(M)
def path_cost(Wl,L,seq):
    return sum(Wl[seq[k]][seq[k+1]] for k in range(len(seq)-1))+L[seq[-1]]
def sa_path(Wl,L,iters,seed,T0=2.0,T1=0.05):
    rnd=random.Random(seed); n=len(L)
    seq=list(range(n)); rnd.shuffle(seq)
    cur=path_cost(Wl,L,seq); best=cur; bseq=seq[:]
    for it in range(iters):
        T=T0*(T1/T0)**(it/iters)
        # segment move
        a=rnd.randrange(n); ln=rnd.randint(1,3)
        if a+ln>n: continue
        seg=seq[a:a+ln]; rest=seq[:a]+seq[a+ln:]
        b=rnd.randrange(len(rest)+1)
        if b==a: continue
        new=rest[:b]+seg+rest[b:]
        c=path_cost(Wl,L,new)
        if c<=cur or rnd.random()<math.exp((cur-c)/T):
            seq=new; cur=c
            if c<best: best=c; bseq=seq[:]
    return best,bseq
if __name__=='__main__':
    wl=Workload(WL['W1']); L,W=edge_w(wl); n=len(L)
    Wl=W; Wn=np.array([[W[i][j] if W[i][j] is not None else -10**6 for j in range(n)] for i in range(n)],dtype=float)
    for seed in range(int(sys.argv[1])):
        b,s=sa_path(Wl,L,int(sys.argv[2]),seed)
        print('path',b,'true',true_cost(L,Wn,s),flush=True)
