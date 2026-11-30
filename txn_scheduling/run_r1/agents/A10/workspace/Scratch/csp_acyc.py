import sys, time
sys.path.insert(0,'/app')
from txn_simulator import Workload
from workloads import WORKLOAD_1, WORKLOAD_2, WORKLOAD_3
from dagmodel import build
from csp import to_order
sys.setrecursionlimit(10000)
def solve(w,H,tlimit):
    L,d=build(w); n=w.num_txns
    nbr=[[j for j in range(n) if j!=i and d[i][j] is not None] for i in range(n)]
    forb=[{j:list(range(-d[j][i]+1, d[i][j])) for j in nbr[i]} for i in range(n)]
    sig=[tuple(sorted(w.txns[i])) for i in range(n)]; same={}; prev={}
    for i in range(n): same.setdefault(sig[i],[]).append(i)
    for g in same.values():
        for a,b in zip(g,g[1:]): prev[b]=a
    dom=[set(range(1,H-L[i]+2)) for i in range(n)]
    s=[None]*n; anc=[0]*n; desc=[0]*n; t0=time.time(); nodes=[0]
    def dfs():
        nodes[0]+=1
        if time.time()-t0>tlimit: raise TimeoutError
        un=[i for i in range(n) if s[i] is None]
        if not un: return True
        i=min(un,key=lambda x:(len(dom[x]),-len(nbr[x])))
        vals=sorted(dom[i])
        if i in prev and s[prev[i]] is not None: vals=[v for v in vals if v>s[prev[i]]]
        for v in vals:
            A=0; D=0
            for j in nbr[i]:
                if s[j] is not None:
                    if v-s[j]>=d[j][i]: A|=anc[j]|(1<<j)
                    else: D|=desc[j]|(1<<j)
            if A&D: continue
            removed=[]; ok=True
            for j in nbr[i]:
                if s[j] is None:
                    for o in forb[i][j]:
                        x=v+o
                        if x in dom[j]: dom[j].discard(x); removed.append((j,x))
                    if not dom[j]: ok=False; break
            if ok:
                sa=anc[:]; sd=desc[:]
                bi=1<<i
                for a in range(n):
                    if A>>a&1: desc[a]|=D|bi
                    if D>>a&1: anc[a]|=A|bi
                anc[i]=A; desc[i]=D; s[i]=v
                if dfs(): return True
                s[i]=None; anc[:]=sa; desc[:]=sd
            for j,x in removed: dom[j].add(x)
        return False
    try: r=dfs()
    except TimeoutError: return None,nodes[0]
    return (s if r else False),nodes[0]
if __name__=='__main__':
    wl={'1':WORKLOAD_1,'2':WORKLOAD_2,'3':WORKLOAD_3}[sys.argv[1]]; w=Workload(wl)
    for H in map(int,sys.argv[2].split(',')):
        t=time.time(); r,nodes=solve(w,H,float(sys.argv[3]))
        msg='timeout' if r is None else ('INFEASIBLE' if r is False else 'feasible')
        extra=''
        if r:
            o=to_order(w,r); extra='order cost %s'%(w.get_opt_seq_cost(o) if o else 'cyclic')
        print('H',H,msg,'nodes',nodes,'%.1fs'%(time.time()-t),extra,flush=True)
