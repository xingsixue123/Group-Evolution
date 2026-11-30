from fastsim import *
import random, math
wl=Workload(WORKLOAD_3); T,nk=compile_wl(wl); n=len(T)
rk=[ [k for w,k,p in T[i][0] if not w][0] for i in range(n)]
wk=[ [k for w,k,p in T[i][0] if w][0] for i in range(n)]
def build(sig, rng=None):
    early=[i for i in range(n) if sig[rk[i]]<sig[wk[i]]]
    late=[i for i in range(n) if sig[rk[i]]>sig[wk[i]]]
    key=lambda i:(-sig[rk[i]], rng.random() if rng else 0)
    return sorted(early,key=key)+sorted(late,key=key)
rng=random.Random(0)
best=999
for rep in range(20):
    sig=list(range(nk)); rng.shuffle(sig)
    c=cost(T,nk,build(sig)); temp=2
    for it in range(4000):
        a,b=rng.sample(range(nk),2); sig[a],sig[b]=sig[b],sig[a]
        c2=cost(T,nk,build(sig))
        if c2<=c or rng.random()<math.exp((c-c2)/temp): c=c2
        else: sig[a],sig[b]=sig[b],sig[a]
        temp=max(0.1,temp*0.999)
        if c<best: best=c; bs=sig[:]; print('best',best,flush=True)
print(best, bs)
