import sys, random, math, time
sys.path.insert(0,'/workspace/Scratch')
from fasteval import *
def cost2(T, nk, seq):
    NEG=-10**9; lw=[NEG]*nk; mx=[NEG]*nk; M=0; S=0
    for i in seq:
        L,ops=T[i]; s=1
        for k,p,w in ops:
            if w:
                if mx[k]!=NEG and mx[k]+1-p>s: s=mx[k]+1-p
            elif lw[k]!=NEG and lw[k]+1-p>s: s=lw[k]+1-p
        for k,p,w in ops:
            t=s+p
            if w: lw[k]=t
            if t>mx[k]: mx[k]=t
        e=s+L-1; S+=e
        if e>M: M=e
    return M, S
def sa(T,nk,n,secs,seed,T0=1.0,T1=0.02,lam=0.002):
    rnd=random.Random(seed); seq=list(range(n)); rnd.shuffle(seq)
    def f(q): m,s=cost2(T,nk,q); return m+lam*s, m
    c,cm=f(seq); best=cm; bseq=seq[:]; t0=time.time()
    while True:
        el=(time.time()-t0)/secs
        if el>=1: break
        temp=T0*(T1/T0)**el
        for _ in range(100):
            i=rnd.randrange(n); j=rnd.randrange(n)
            if i==j: continue
            s2=seq[:]
            if rnd.random()<0.7: x=s2.pop(i); s2.insert(j,x)
            else: s2[i],s2[j]=s2[j],s2[i]
            c2,m2=f(s2)
            if c2<=c or rnd.random()<math.exp((c-c2)/temp):
                seq=s2;c=c2
                if m2<best: best=m2; bseq=seq[:]
    return best,bseq
if __name__=='__main__':
    which=int(sys.argv[1]); secs=float(sys.argv[2]); seed=int(sys.argv[3]); lam=float(sys.argv[4])
    wl=Workload([WORKLOAD_1,WORKLOAD_2,WORKLOAD_3][which]); T,nk=compile_wl(wl)
    b,s=sa(T,nk,100,secs,seed,lam=lam)
    print('W',which+1,'lam',lam,'best',b,'check',wl.get_opt_seq_cost(s))
