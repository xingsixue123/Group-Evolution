import sys, random, math
sys.path.insert(0,'.')
from fast2 import *
wl=Workload(WORKLOAD_3); T,nk=compile_wl(wl)
# each txn: read key a (pos0), write key b (pos 8)
ab=[(ops[0][0], ops[-1][0]) for ops,L in T]
def build(rank, rng=None):
    l0=[t for t in range(100) if rank[ab[t][0]]<rank[ab[t][1]]]
    l1=[t for t in range(100) if rank[ab[t][0]]>rank[ab[t][1]]]
    key=lambda t:(-rank[ab[t][0]], ab[t][1], rng.random() if rng else 0)
    return sorted(l0,key=key)+sorted(l1,key=lambda t:(rank[ab[t][0]], ab[t][1], rng.random() if rng else 0))
best=99
rng=random.Random(1)
for rest in range(200):
    rank=list(range(nk)); rng.shuffle(rank)
    c=cost(build(rank),T,nk)
    for it in range(400):
        i,j=rng.randrange(nk),rng.randrange(nk); r2=rank[:]; r2[i],r2[j]=r2[j],r2[i]
        c2=cost(build(r2),T,nk)
        if c2<=c: rank,c=r2,c2
    best=min(best,c)
print('2-layer best',best)
# verify with official simulator & polish with SA from the constructed order
rng=random.Random(2); bestseq=None; best=99
for rest in range(60):
    rank=list(range(nk)); rng.shuffle(rank)
    c=cost(build(rank),T,nk)
    for it in range(400):
        i,j=rng.randrange(nk),rng.randrange(nk); r2=rank[:]; r2[i],r2[j]=r2[j],r2[i]
        c2=cost(build(r2),T,nk)
        if c2<=c: rank,c=r2,c2
    if c<best: best=c; bestseq=build(rank)
print('official cost', wl.get_opt_seq_cost(bestseq), sorted(bestseq)==list(range(100)))
seq=bestseq; c=best
for it in range(300000):
    i=rng.randrange(100); j=rng.randrange(100); s2=seq[:]; x=s2.pop(i); s2.insert(j,x)
    c2=cost(s2,T,nk)
    if c2<=c or rng.random()<math.exp((c-c2)/0.3): seq,c=s2,c2
    if c<best: best=c; print('improved',best, wl.get_opt_seq_cost(seq))
print('after polish',best)
