from dmat import *
import random, time
wl=Workload(WORKLOAD_1); T,nk=compile_wl(wl); D=np.load('D1.npy'); n=len(T)
Dl=D.tolist()
def chain(seq): return 16+sum(Dl[seq[t]][seq[t+1]] for t in range(len(seq)-1))
def true(seq): return cost(T,nk,seq)
# ATSP local search: Or-opt (relocate segments len 1-3) on chain cost, random restarts
def atsp_ls(seq):
    best=chain(seq); improved=True
    while improved:
        improved=False
        for L in (1,2,3):
            for i in range(n-L+1):
                seg=seq[i:i+L]; rest=seq[:i]+seq[i+L:]
                for j in range(len(rest)+1):
                    if j==i: continue
                    cand=rest[:j]+seg+rest[j:]
                    c=chain(cand)
                    if c<best: best=c; seq=cand; improved=True; break
                if improved: break
            if improved: break
    return best,seq
random.seed(1)
t0=time.time()
seq=list(range(n)); random.shuffle(seq)
# greedy nearest neighbor
for start in range(3):
    s=[random.randrange(n)]; left=set(range(n))-set(s)
    while left:
        j=min(left,key=lambda j:Dl[s[-1]][j]); s.append(j); left.remove(j)
    print('NN chain',chain(s),'true',true(s))
    # cheap ls: 2-step improvement on chain with first-improvement but limited time
    c,s2=atsp_ls(s)
    print(' after Or-opt chain',c,'true',true(s2), time.time()-t0)
