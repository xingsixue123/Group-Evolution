import sys, random, time
sys.path.insert(0,'/workspace/Scratch')
from fasteval import *
from delta import delta_matrix
from sa import sa
import numpy as np
wl=Workload(WORKLOAD_1); T,nk=compile_wl(wl); n=100
D=delta_matrix(T,n).tolist()
def chain(seq): return 16+sum(D[seq[t]][seq[t+1]] for t in range(len(seq)-1))
# SA schedule
b,s,_=sa(T,nk,n,20,5)
print('SA makespan',b,'chain',chain(s))
# ATSP local search: SA on chain objective with or-opt (segment move) moves
def atsp_sa(secs, seed):
    rnd=random.Random(seed); seq=list(range(n)); rnd.shuffle(seq)
    c=chain(seq); best=c; bs=seq[:]; t0=time.time()
    import math
    while time.time()-t0<secs:
        el=(time.time()-t0)/secs; temp=3*(0.05/3)**el
        for _ in range(200):
            L=rnd.randint(1,3); i=rnd.randrange(n-L+1); seg=seq[i:i+L]; rest=seq[:i]+seq[i+L:]
            j=rnd.randrange(len(rest)+1)
            s2=rest[:j]+seg+rest[j:]
            c2=chain(s2)
            if c2<=c or rnd.random()<math.exp((c-c2)/temp):
                seq=s2;c=c2
                if c<best: best=c; bs=seq[:]
    return best,bs
for sd in range(3):
    cb,cs=atsp_sa(30,sd)
    print('ATSP chain',cb,'real makespan',cost(T,nk,cs))
