import sys, time, random
sys.path.insert(0,'/app')
from txn_simulator import Workload
from workloads import WORKLOAD_1, WORKLOAD_2, WORKLOAD_3
from dagmodel import build
sys.setrecursionlimit(10000)

def solve(w, H, tlimit=60, seed=0):
    """find starts s_i in [1,H-L_i+1] with s_j-s_i not in (-d(j,i), d(i,j)) for all conflicting pairs"""
    rnd=random.Random(seed)
    L,d=build(w); n=w.num_txns
    nbr=[[j for j in range(n) if j!=i and d[i][j] is not None] for i in range(n)]
    # forbidden offset sets: for i placed at t, j cannot be at t+o for o in (-d(j,i), d(i,j))
    forb=[{j:list(range(-max(d[j][i],0)+1, max(d[i][j],0))) for j in nbr[i]} for i in range(n)]
    sig=[tuple(sorted(w.txns[i])) for i in range(n)]
    # identical txns: symmetry breaking s_a < s_b for same signature (they conflict if they write anything)
    same={}
    for i in range(n): same.setdefault(sig[i],[]).append(i)
    prev={}
    for g in same.values():
        for a,b in zip(g,g[1:]): prev[b]=a
    dom=[set(range(1,H-L[i]+2)) for i in range(n)]
    s=[None]*n
    t0=time.time(); nodes=[0]
    def dfs():
        nodes[0]+=1
        if time.time()-t0>tlimit: raise TimeoutError
        un=[i for i in range(n) if s[i] is None]
        if not un: return True
        i=min(un,key=lambda x:(len(dom[x]),-len(nbr[x])))
        vals=sorted(dom[i])
        if i in prev and s[prev[i]] is not None: vals=[v for v in vals if v>s[prev[i]]]
        for v in vals:
            removed=[]; ok=True
            for j in nbr[i]:
                if s[j] is None:
                    for o in forb[i][j]:
                        x=v+o
                        if x in dom[j]: dom[j].discard(x); removed.append((j,x))
                    if not dom[j]: ok=False; break
            if ok:
                s[i]=v
                if dfs(): return True
                s[i]=None
            for j,x in removed: dom[j].add(x)
        return False
    try:
        r=dfs()
    except TimeoutError:
        return None, nodes[0]
    return (s if r else False), nodes[0]

def to_order(w,s):
    L,d=build(w); n=w.num_txns
    # orient i->j if s_j-s_i >= d(i,j)
    indeg=[0]*n; out=[[] for _ in range(n)]
    for i in range(n):
        for j in range(n):
            if i!=j and d[i][j] is not None and s[j]-s[i]>=d[i][j]:
                out[i].append(j); indeg[j]+=1
    q=sorted([i for i in range(n) if indeg[i]==0],key=lambda x:s[x]); order=[]
    while q:
        i=q.pop(0); order.append(i)
        for j in out[i]:
            indeg[j]-=1
            if indeg[j]==0: q.append(j)
    return order if len(order)==n else None

if __name__=='__main__':
    wl={'1':WORKLOAD_1,'2':WORKLOAD_2,'3':WORKLOAD_3}[sys.argv[1]]
    w=Workload(wl)
    for H in map(int,sys.argv[2].split(',')):
        t=time.time(); r,nodes=solve(w,H,float(sys.argv[3]))
        msg='timeout' if r is None else ('INFEASIBLE' if r is False else 'feasible')
        extra=''
        if r:
            o=to_order(w,r); extra='order cost %s'%(w.get_opt_seq_cost(o) if o else 'cyclic')
        print('H',H,msg,'nodes',nodes,'%.1fs'%(time.time()-t),extra,flush=True)
