import sys, random, math, time
sys.path.insert(0,'/workspace/Scratch')
from fast2 import *
def cost2(seq,T,nk):
    lastA=[-1]*nk; lastW=[-1]*nk; ms=0; ends=[]
    for j in seq:
        ops,L=T[j]; s=0
        for k,p,w in ops:
            v=(lastA[k] if w else lastW[k])+1-p
            if v>s: s=v
        for k,p,w in ops:
            t=s+p
            if t>lastA[k]: lastA[k]=t
            if w and t>lastW[k]: lastW[k]=t
        ends.append(s+L)
    ms=max(ends)
    # tie-break: sum of squared end times (pushes the tail down)
    return ms, ms + sum(e*e for e in ends)/(len(ends)*ms*ms)*0.999
def sa(T,nk,secs,seed,T0,T1):
    rng=random.Random(seed); n=len(T)
    seq=list(range(n)); rng.shuffle(seq); m,c=cost2(seq,T,nk); best=m; bs=seq[:]
    t0=time.time(); it=0
    while True:
        if it%256==0:
            frac=(time.time()-t0)/secs
            if frac>=1: break
            Temp=T0*(T1/T0)**frac
        it+=1
        i=rng.randrange(n); j=rng.randrange(n)
        s2=seq[:]; x=s2.pop(i); s2.insert(j,x)
        m2,c2=cost2(s2,T,nk)
        if c2<=c or rng.random()<math.exp((c-c2)/Temp):
            seq=s2;c=c2
            if m2<best: best=m2; bs=seq[:]
    return best,bs,it
if __name__=='__main__':
    W={'1':WORKLOAD_1,'2':WORKLOAD_2,'3':WORKLOAD_3}[sys.argv[1]]
    wl=Workload(W); T,nk=compile_wl(wl)
    for seed in range(int(sys.argv[3])):
        b,bs,it=sa(T,nk,float(sys.argv[2]),seed,float(sys.argv[4]),float(sys.argv[5])); print(sys.argv[1:],'seed',seed,'best',b,'iters',it, wl.get_opt_seq_cost(bs),flush=True)
