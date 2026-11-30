import sys, random, math, time
sys.path.insert(0,'/app')
from txn_simulator import Workload
from workloads import WORKLOAD_1, WORKLOAD_2, WORKLOAD_3
def compile_wl(wl):
    keys={}
    T=[]
    for t in wl.txns:
        ops=[]
        for (o,k,p,L) in t:
            ki=keys.setdefault(k,len(keys)); ops.append((ki,p-1,o=='w'))
        T.append((ops, t[0][3]))
    return T,len(keys)
def cost(seq,T,nk):
    lastA=[-1]*nk; lastW=[-1]*nk; ms=0
    for j in seq:
        ops,L=T[j]; s=0
        for k,p,w in ops:
            v=(lastA[k] if w else lastW[k])+1-p
            if v>s: s=v
        for k,p,w in ops:
            t=s+p
            if t>lastA[k]: lastA[k]=t
            if w and t>lastW[k]: lastW[k]=t
        e=s+L
        if e>ms: ms=e
    return ms
def sa(T,nk,secs,seed):
    rng=random.Random(seed); n=len(T)
    seq=list(range(n)); rng.shuffle(seq); c=cost(seq,T,nk); best=c; bs=seq[:]
    t0=time.time(); it=0; Temp=2.0
    while time.time()-t0<secs:
        it+=1
        frac=(time.time()-t0)/secs; Temp=2.0*(0.02/2.0)**frac
        i=rng.randrange(n); j=rng.randrange(n)
        s2=seq[:]; x=s2.pop(i); s2.insert(j,x)
        c2=cost(s2,T,nk)
        if c2<=c or rng.random()<math.exp((c-c2)/Temp):
            seq=s2;c=c2
            if c<best: best=c; bs=seq[:]
    return best,bs,it
if __name__=='__main__':
    W={'1':WORKLOAD_1,'2':WORKLOAD_2,'3':WORKLOAD_3}[sys.argv[1]]
    wl=Workload(W); T,nk=compile_wl(wl)
    for _ in range(200):
        s=list(range(100)); random.shuffle(s); assert cost(s,T,nk)==wl.get_opt_seq_cost(s)
    for seed in range(int(sys.argv[3])):
        b,bs,it=sa(T,nk,float(sys.argv[2]),seed); print('seed',seed,'best',b,'iters',it, wl.get_opt_seq_cost(bs))
