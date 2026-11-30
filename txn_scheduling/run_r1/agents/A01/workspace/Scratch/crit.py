from fastsim import *
import sys, ast
from collections import Counter
def critical(T,nk,seq):
    n=len(T)
    W=[(0,-1)]*nk; A=[(0,-1)]*nk  # (time, txn index in seq)
    S={}; par={}
    for idx,i in enumerate(seq):
        ops,L=T[i]; s=1; who=None
        for (w,k,p) in ops:
            src=A[k] if w else W[k]
            t=src[0]+2-p
            if t>s: s=t; who=(src[1],k,p,w)
        S[i]=s; par[i]=who
        for (w,k,p) in ops:
            t=s+p-1
            if t>A[k][0]: A[k]=(t,i)
            if w and t>W[k][0]: W[k]=(t,i)
    last=max(seq,key=lambda i:S[i]+T[i][1]-1)
    path=[]; x=last
    while x is not None:
        path.append((x,S[x],par[x])); x=par[x][0] if par[x] else None
    return S[last]+T[last][1]-1, path[::-1]
if __name__=='__main__':
    W={'1':WORKLOAD_1,'2':WORKLOAD_2,'3':WORKLOAD_3}[sys.argv[1]]
    wl=Workload(W); T,nk=compile_wl(wl)
    seq=ast.literal_eval(open(sys.argv[2]).read().split('\n')[1])
    ms,path=critical(T,nk,seq)
    print('ms',ms,'critical path length',len(path))
    pos={t:i for i,t in enumerate(seq)}
    gaps=[]; keys=Counter()
    for a,b in zip(path,path[1:]):
        gaps.append(b[1]-a[1]); keys[b[2][1]]+=1
    print('start gaps',Counter(gaps)); print('keys on crit',keys.most_common(10))
    print('order-distance of crit edges',Counter(pos[b[0]]-pos[a[0]] for a,b in zip(path,path[1:])).most_common(10))
