from fastsim import *
def keylb(T,nk):
    best=(max(L for _,L in T),None)
    ops_by_key=[[] for _ in range(nk)]
    for ops,L in T:
        for w,k,p in ops: ops_by_key[k].append((w,p,L-p))
    for k in range(nk):
        o=ops_by_key[k]
        for a in set(x[1] for x in o):
            for b in set(x[2] for x in o):
                S=[x for x in o if x[1]>=a and x[2]>=b]
                cnt=sum(1 for x in S if x[0])+(1 if any(not x[0] for x in S) else 0)
                if cnt and a+b+cnt-1>best[0]: best=(a+b+cnt-1,(k,a,b,cnt))
    return best
for name,W_ in [('W1',WORKLOAD_1),('W2',WORKLOAD_2),('W3',WORKLOAD_3)]:
    wl=Workload(W_); T,nk=compile_wl(wl); print(name, keylb(T,nk))
