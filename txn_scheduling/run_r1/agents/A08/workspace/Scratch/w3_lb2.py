# exact min makespan of a subset of W3 via DFS with Pareto dominance on per-key (maxW, maxAccess) state
import sys, time; sys.path.insert(0,'/workspace/Scratch')
from model import *
from collections import Counter
sys.setrecursionlimit(10000)
w = Workload(WLS[2])
ks = set(int(a) for a in sys.argv[1].split(','))
types = Counter()
for t in w.txns:
    x=int(t[0][1]); y=int(t[1][1])
    if y in ks or x in ks: types[(x,y)]+=1
TL = list(types); KEYS = sorted(set(k for t in TL for k in t)); KI={k:i for i,k in enumerate(KEYS)}; nk=len(KEYS)
print('types', len(TL), 'n', sum(types.values()), 'keys', KEYS, flush=True)
def solve(T, cap):
    front = {}
    nodes=[0]
    def dominated(cnt, vec):
        lst = front.get(cnt)
        if lst is None: front[cnt]=[vec]; return False
        for v in lst:
            if all(a<=b for a,b in zip(v,vec)): return True
        lst[:] = [v for v in lst if not all(b<=a for a,b in zip(v,vec))]
        lst.append(vec); return False
    def dfs(cnt, vec):
        nodes[0]+=1
        if nodes[0]>cap: raise TimeoutError
        if sum(cnt)==0: return True
        if dominated(cnt, vec): return False
        # bound: per key remaining writers
        for k in KEYS:
            r = sum(c for t,c in zip(TL,cnt) if t[1]==k)
            if r and max(vec[nk+KI[k]]+1, 9) + r - 1 > T: return False
        cands=[]
        for idx,(x,y) in enumerate(TL):
            if cnt[idx]==0: continue
            xi, yi = KI[x], KI[y]
            s = max(1, vec[xi]+1, vec[nk+yi]+1-8)
            if s+8 > T: continue
            cands.append((s, idx))
        cands.sort()
        for s, idx in cands:
            x,y=TL[idx]; xi, yi = KI[x], KI[y]
            v=list(vec)
            v[nk+xi]=max(v[nk+xi], s)
            v[yi]=max(v[yi], s+8); v[nk+yi]=max(v[nk+yi], s+8)
            c=list(cnt); c[idx]-=1
            if dfs(tuple(c), tuple(v)): return True
        return False
    return dfs(tuple(types[t] for t in TL), tuple([0]*(2*nk))), nodes[0]
for T in range(int(sys.argv[2]), 40):
    t0=time.time()
    try:
        ok, ns = solve(T, int(sys.argv[3])); print('T',T,'feasible' if ok else 'INFEASIBLE (proved)', ns, round(time.time()-t0,1), flush=True)
        if ok: break
    except TimeoutError:
        print('T',T,'undecided (node cap)', round(time.time()-t0,1), flush=True)
