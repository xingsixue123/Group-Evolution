import sys, random, math, time
from dmodel import *
from sa import *
def pathcost(D,L,seq):
    return sum(D[seq[i]][seq[i+1]] for i in range(len(seq)-1))+L[seq[-1]]
def run_atsp(W,secs,seed):
    random.seed(seed)
    w=Workload(W); D,L=dmatrix(w); n=w.num_txns
    seq=list(range(n)); random.shuffle(seq); cur=pathcost(D,L,seq); best=cur; bs=seq[:]
    t0=time.time(); it=0
    while time.time()-t0<secs:
        it+=1; frac=(time.time()-t0)/secs; T=3*(1-frac)+0.05
        # segment move (or-opt) of length 1..3
        k=random.randint(1,3); i=random.randrange(n-k+1); seg=seq[i:i+k]; rest=seq[:i]+seq[i+k:]
        j=random.randrange(len(rest)+1); new=rest[:j]+seg+rest[j:]
        c=pathcost(D,L,new)
        if c<=cur or random.random()<math.exp((cur-c)/T):
            seq=new;cur=c
            if c<best: best=c; bs=seq[:]
    return best, cost(D,L,bs), w.get_opt_seq_cost(bs)
print(run_atsp(WORKLOAD_1,float(sys.argv[1]),int(sys.argv[2])))
