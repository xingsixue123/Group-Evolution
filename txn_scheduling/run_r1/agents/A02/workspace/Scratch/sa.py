import sys, random, math, time
sys.path.insert(0,'/workspace/Scratch')
from fasteval import *
def sa(T,nk,n,secs,seed,T0=2.0,T1=0.05):
    rnd = random.Random(seed)
    seq = list(range(n)); rnd.shuffle(seq)
    c = cost(T,nk,seq); best=c; bseq=seq[:]
    t0=time.time(); it=0
    while True:
        el = (time.time()-t0)/secs
        if el>=1: break
        temp = T0*(T1/T0)**el
        for _ in range(100):
            it+=1
            i = rnd.randrange(n); j = rnd.randrange(n)
            if i==j: continue
            s2 = seq[:]
            if rnd.random()<0.7:
                x = s2.pop(i); s2.insert(j,x)
            else:
                s2[i],s2[j]=s2[j],s2[i]
            c2 = cost(T,nk,s2)
            if c2<=c or rnd.random()<math.exp((c-c2)/temp):
                seq=s2; c=c2
                if c<best: best=c; bseq=seq[:]
    return best,bseq,it
if __name__=='__main__':
    which=int(sys.argv[1]); secs=float(sys.argv[2]); seed=int(sys.argv[3])
    W=[WORKLOAD_1,WORKLOAD_2,WORKLOAD_3][which]
    wl=Workload(W); T,nk=compile_wl(wl)
    t=time.time(); 
    for _ in range(1000): cost(T,nk,list(range(100)))
    print('eval ms', (time.time()-t))
    b,s,it=sa(T,nk,wl.num_txns,secs,seed)
    print('W',which+1,'best',b,'iters',it, 'check', wl.get_opt_seq_cost(s))
