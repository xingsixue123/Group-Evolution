import sys,random,time,math; sys.path.insert(0,'/workspace/Scratch/r1'); sys.path.insert(0,'/app')
from eng import *; from txn_simulator import Workload; import workloads
NEG=-10**9
def dpair(T,L):
    n=len(T); D=[[NEG]*n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            if i==j: continue
            b=NEG
            for k,p,w in T[i]:
                for k2,p2,w2 in T[j]:
                    if k==k2 and (w or w2): b=max(b,p-p2+1)
            D[i][j]=b
    return D
def decode(lab,h,pref,n):
    seq=[]
    for l in range(h):
        S=[i for i in range(n) if lab[i]==l]
        # Kahn on pref (pref[i] = set of j that i should precede)
        indeg={i:0 for i in S}; Sset=set(S)
        for i in S:
            for j in pref[i]:
                if j in Sset: indeg[j]+=1
        rem=set(S)
        while rem:
            z=[i for i in rem if indeg[i]==0]
            if not z: z=[min(rem,key=lambda i:indeg[i])]
            for i in z:
                rem.discard(i); seq.append(i)
                for j in pref[i]:
                    if j in rem: indeg[j]-=1
    return seq
def run(name,h,iters,seed,t0=1.5,t1=0.05):
    w=Workload(getattr(workloads,name)); T,L,K=prep(w); n=len(T); rng=random.Random(seed)
    D=dpair(T,L)
    pref=[set(j for j in range(n) if j!=i and D[i][j]>NEG and D[i][j]<D[j][i]) for i in range(n)]
    lab=[rng.randrange(h) for _ in range(n)]
    cur=cost(T,L,K,decode(lab,h,pref,n)); best=cur; bl=lab[:]
    for it in range(iters):
        temp=t0*(t1/t0)**(it/iters)
        i=rng.randrange(n); old=lab[i]; lab[i]=rng.randrange(h)
        if lab[i]==old: continue
        c=cost(T,L,K,decode(lab,h,pref,n))
        if c<=cur or rng.random()<math.exp((cur-c)/temp):
            cur=c
            if c<best: best=c; bl=lab[:]
        else: lab[i]=old
    s=decode(bl,h,pref,n)
    return best,w.get_opt_seq_cost(s)
if __name__=='__main__':
    h=int(sys.argv[1]); seed=int(sys.argv[2]); it=int(sys.argv[3])
    t=time.time(); print('h',h,'seed',seed,run('WORKLOAD_3',h,it,seed),'%.0fs'%(time.time()-t))
