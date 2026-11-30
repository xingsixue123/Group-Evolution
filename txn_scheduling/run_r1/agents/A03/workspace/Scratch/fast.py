import sys, random, math, time
sys.path.insert(0,'/app')
from txn_simulator import Workload
from workloads import WORKLOAD_1, WORKLOAD_2, WORKLOAD_3
WL={'W1':WORKLOAD_1,'W2':WORKLOAD_2,'W3':WORKLOAD_3}
def compile_wl(wl):
    keys={}
    T=[]
    for ops in wl.txns:
        r=[];w=[]
        for (o,k,p,Ln) in ops:
            kid=keys.setdefault(k,len(keys))
            (w if o=='w' else r).append((kid,p))
        T.append((r,w,wl.txns[0][0][3] if False else ops[0][3]))
    return T,len(keys)
def cost(T,K,seq):
    mw=[-10**9]*K; ma=[-10**9]*K; M=0
    for j in seq:
        r,w,Ln=T[j]; s=1
        for k,p in r:
            v=mw[k]+2-p
            if v>s: s=v
        for k,p in w:
            v=ma[k]+2-p
            if v>s: s=v
        for k,p in r:
            t=s+p-1
            if t>ma[k]: ma[k]=t
        for k,p in w:
            t=s+p-1
            if t>ma[k]: ma[k]=t
            if t>mw[k]: mw[k]=t
        e=s+Ln-1
        if e>M: M=e
    return M
if __name__=='__main__':
    name=sys.argv[1]; secs=float(sys.argv[2]); seed=int(sys.argv[3])
    wl=Workload(WL[name]); T,K=compile_wl(wl); n=len(T)
    rnd=random.Random(seed)
    for _ in range(50):
        s=list(range(n)); rnd.shuffle(s); assert cost(T,K,s)==wl.get_opt_seq_cost(s)
    seq=list(range(n)); rnd.shuffle(seq); cur=cost(T,K,seq); best=cur
    t0=time.time(); it=0; T0=3.0; T1=0.1
    while True:
        el=time.time()-t0
        if el>secs: break
        Tm=T0*(T1/T0)**(el/secs)
        for _ in range(100):
            it+=1
            a=rnd.randrange(n); b=rnd.randrange(n)
            if a==b: continue
            new=seq[:]; x=new.pop(a); new.insert(b,x)
            c=cost(T,K,new)
            if c<=cur or rnd.random()<math.exp((cur-c)/Tm):
                seq=new; cur=c
                if c<best: best=c
    print(name,'best',best,'iters',it)
