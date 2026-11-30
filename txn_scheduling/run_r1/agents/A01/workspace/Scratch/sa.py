from fastsim import *
import random, time, math, sys
def sa(T,nk,secs,seed=0,init=None):
    rng=random.Random(seed); n=len(T)
    seq=init[:] if init else list(range(n))
    if not init: rng.shuffle(seq)
    cur=cost(T,nk,seq); best=cur; bseq=seq[:]
    t0=time.time(); it=0; T0=2.0
    while True:
        it+=1
        if it%200==0:
            el=time.time()-t0
            if el>secs: break
            temp=T0*(1-el/secs)+0.05
        else:
            temp=locals().get('temp',T0)
        i=rng.randrange(n); j=rng.randrange(n)
        if i==j: continue
        x=seq.pop(i); seq.insert(j,x)
        c=cost(T,nk,seq)
        if c<=cur or rng.random()<math.exp((cur-c)/temp):
            cur=c
            if c<best: best=c; bseq=seq[:]
        else:
            seq.pop(j); seq.insert(i,x)
    return best,bseq,it
if __name__=='__main__':
    W={'1':WORKLOAD_1,'2':WORKLOAD_2,'3':WORKLOAD_3}[sys.argv[1]]
    wl=Workload(W); T,nk=compile_wl(wl)
    b,s,it=sa(T,nk,float(sys.argv[2]),int(sys.argv[3]))
    print('best',b,'iters',it, 'check', wl.get_opt_seq_cost(s))
    print(s)
