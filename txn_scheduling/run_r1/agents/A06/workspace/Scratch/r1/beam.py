import sys,random,time,math,heapq; sys.path.insert(0,'/workspace/Scratch/r1'); sys.path.insert(0,'/app')
from eng import *; from txn_simulator import Workload; import workloads
def beam(T,lens,K,W,rng,mode=0,noise=0.0):
    n=len(T)
    freq=[0]*K
    for ops in T:
        for k,p,w in ops: freq[k]+=1
    # initial states: start with empty
    states=[([-1]*K,[-1]*K,0,[],frozenset(range(n)),0.0)]
    for depth in range(n):
        cand=[]
        for si,(A,Wt,M,seq,rem,sc) in enumerate(states):
            for x in rem:
                ops=T[x]; s=0
                for k,p,w in ops:
                    b=(A[k] if w else Wt[k])+1-p
                    if b>s: s=b
                d=0.0
                for k,p,w in ops:
                    v=s+p
                    if v>A[k]: d+=freq[k]*(v-max(A[k],0))
                e=s+lens[x]; M2=M if M>e else e
                key=(sc+d)/1.0 + (rng.random()*noise if noise else 0) + (M2*1000 if mode==1 else 0)
                cand.append((key,si,x,s,M2))
        best=heapq.nsmallest(W,cand)
        new=[]; seen=set()
        for key,si,x,s,M2 in best:
            A,Wt,M,seq,rem,sc=states[si]
            A2=A[:]; W2=Wt[:]
            for k,p,w in T[x]:
                v=s+p
                if v>A2[k]: A2[k]=v
                if w and v>W2[k]: W2[k]=v
            sig=(rem-{x}, tuple(A2))
            if sig in seen: continue
            seen.add(sig)
            new.append((A2,W2,M2,seq+[x],rem-{x},key))
        states=new
    b=min(states,key=lambda s:s[2]); return b[2],b[3]
if __name__=='__main__':
    name=sys.argv[1]; W=int(sys.argv[2]); mode=int(sys.argv[3])
    w=Workload(getattr(workloads,name)); T,L,K=prep(w); rng=random.Random(1)
    t=time.time(); m,s=beam(T,L,K,W,rng,mode); print(name,'W',W,'mode',mode,m,w.get_opt_seq_cost(s),'%.0fs'%(time.time()-t))
    import json; json.dump(s,open(f'/workspace/Scratch/r1/logs/beam_{name}_{W}_{mode}.json','w'))
