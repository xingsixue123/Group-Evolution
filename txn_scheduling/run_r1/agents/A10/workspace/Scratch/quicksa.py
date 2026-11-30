import sys, random, math, time
sys.path.insert(0,'/app')
from txn_simulator import Workload
from workloads import WORKLOAD_1, WORKLOAD_2, WORKLOAD_3
from fasteval import compile_w

def cost2(seq,T,nk):
    W=[-10**9]*nk; A=[-10**9]*nk; M=0; S=0
    for j in seq:
        rd,wr,L=T[j]; s=1
        for k,p in rd:
            v=W[k]-p+2
            if v>s: s=v
        for k,p in wr:
            v=A[k]-p+2
            if v>s: s=v
        for k,p in rd:
            t=s+p-1
            if t>A[k]: A[k]=t
        for k,p in wr:
            t=s+p-1; W[k]=t
            if t>A[k]: A[k]=t
        e=s+L-1; S+=e
        if e>M: M=e
    return M, S

def sa(W_, secs, seed):
    random.seed(seed)
    w=Workload(W_); T,nk=compile_w(w); n=w.num_txns
    seq=list(range(n)); random.shuffle(seq)
    def f(s):
        M,S=cost2(s,T,nk); return M+S/(n*200.0), M
    cur,curM=f(seq); best=cur; bestM=curM; bestseq=seq[:]
    t0=time.time(); T0,T1=3.0,0.05; it=0
    while True:
        el=time.time()-t0
        if el>secs: break
        temp=T0*(T1/T0)**(el/secs)
        new=seq[:]
        if random.random()<0.7:
            i=random.randrange(n); x=new.pop(i); new.insert(random.randrange(n),x)
        else:
            i,j=random.randrange(n),random.randrange(n); new[i],new[j]=new[j],new[i]
        v,M=f(new); it+=1
        if v<=cur or random.random()<math.exp((cur-v)/temp):
            seq,cur,curM=new,v,M
            if M<bestM: bestM=M; bestseq=new[:]
    assert w.get_opt_seq_cost(bestseq)==bestM
    return bestM, it
if __name__=='__main__':
    wl={'1':WORKLOAD_1,'2':WORKLOAD_2,'3':WORKLOAD_3}[sys.argv[1]]
    print(sys.argv[1:], sa(wl,float(sys.argv[2]),int(sys.argv[3])), flush=True)
