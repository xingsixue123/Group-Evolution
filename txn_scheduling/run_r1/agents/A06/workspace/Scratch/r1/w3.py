import sys,random,time,math; sys.path.insert(0,'/workspace/Scratch/r1'); sys.path.insert(0,'/app')
from eng import *; from txn_simulator import Workload; import workloads
def ends(T,lens,K,seq):
    A=[-1]*K; Wt=[-1]*K; E=[]
    for t in seq:
        ops=T[t]; s=0
        for k,p,w in ops:
            b=(A[k] if w else Wt[k])+1-p
            if b>s: s=b
        for k,p,w in ops:
            x=s+p
            if x>A[k]: A[k]=x
            if w and x>Wt[k]: Wt[k]=x
        E.append(s+lens[t])
    return E
def energy(E,mode):
    M=max(E)
    if mode==0: return M
    if mode==1: return M+sum(1 for e in E if e==M)/len(E)
    if mode==2: return M+sum(E)/(len(E)*M)
    if mode==3: # soft max
        return M+ sum(math.exp(e-M) for e in E)/len(E)
def run(name,mode,iters,seed,t0=1.0,t1=0.05):
    w=Workload(getattr(workloads,name)); T,L,K=prep(w); rng=random.Random(seed); n=100
    seq=list(range(n)); rng.shuffle(seq); cur=energy(ends(T,L,K,seq),mode); best=10**9; bs=None
    for it in range(iters):
        temp=t0*(t1/t0)**(it/iters); q=seq[:]
        r=rng.random()
        i=rng.randrange(n); j=rng.randrange(n)
        if r<0.7: x=q.pop(i); q.insert(j,x)
        else: q[i],q[j]=q[j],q[i]
        E=ends(T,L,K,q); c=energy(E,mode)
        if c<=cur or rng.random()<math.exp((cur-c)/temp):
            seq=q; cur=c; m=max(E)
            if m<best: best=m; bs=q[:]
    return best, w.get_opt_seq_cost(bs)
if __name__=='__main__':
    mode=int(sys.argv[1]); seed=int(sys.argv[2])
    print('mode',mode,'seed',seed,run('WORKLOAD_3',mode,300000,seed))
