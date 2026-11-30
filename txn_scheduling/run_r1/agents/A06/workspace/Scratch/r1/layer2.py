import sys,random,time,math; sys.path.insert(0,'/workspace/Scratch/r1'); sys.path.insert(0,'/app')
from eng import *; from layer import dpair, NEG; from txn_simulator import Workload; import workloads
def kahn(S,pref):
    Sset=set(S); indeg={i:0 for i in S}
    for i in S:
        for j in pref[i]:
            if j in Sset: indeg[j]+=1
    rem=set(S); out=[]
    while rem:
        z=[i for i in rem if indeg[i]==0]
        if not z: z=[min(rem,key=lambda i:indeg[i])]
        for i in z:
            rem.discard(i); out.append(i)
            for j in pref[i]:
                if j in rem: indeg[j]-=1
    return out
def run(name,h,iters,seed,t0=1.5,t1=0.05):
    w=Workload(getattr(workloads,name)); T,L,K=prep(w); n=len(T); rng=random.Random(seed)
    D=dpair(T,L)
    pref=[set(j for j in range(n) if j!=i and D[i][j]>NEG and D[i][j]<D[j][i]) for i in range(n)]
    lab=[rng.randrange(h) for _ in range(n)]
    groups=[kahn([i for i in range(n) if lab[i]==l],pref) for l in range(h)]
    seq=[x for g in groups for x in g]; S=Seq(T,L,K,seq); cur=S.M; best=cur; bseq=seq[:]
    for it in range(iters):
        temp=t0*(t1/t0)**(it/iters)
        i=rng.randrange(n); old=lab[i]; new=rng.randrange(h)
        if new==old: continue
        go=[x for x in groups[old] if x!=i]; gn=kahn(groups[new]+[i],pref)
        ng=groups[:]; ng[old]=go; ng[new]=gn
        lo=sum(len(groups[l]) for l in range(min(old,new)))
        q=[x for g in ng for x in g]
        thr=cur - temp*math.log(rng.random()+1e-300)
        c=S.eval_from(q,lo,int(thr)+1)
        if c<=thr:
            S.set(q,lo); cur=S.M; groups=ng; lab[i]=new
            if cur<best: best=cur; bseq=q[:]
    return best,w.get_opt_seq_cost(bseq),bseq
if __name__=='__main__':
    h=int(sys.argv[1]); seed=int(sys.argv[2]); it=int(sys.argv[3])
    t=time.time(); b,c,s=run('WORKLOAD_3',h,it,seed); print('h',h,'seed',seed,b,c,'%.0fs'%(time.time()-t))
