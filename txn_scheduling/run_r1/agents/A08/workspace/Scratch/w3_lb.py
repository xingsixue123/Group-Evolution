# exact min makespan of a subset of W3 (lower bound for W3), via DFS with per-key state
import sys, time; sys.path.insert(0,'/workspace/Scratch')
from model import *
from collections import Counter
sys.setrecursionlimit(10000)
w = Workload(WLS[2])
key = int(sys.argv[1])
types = Counter()
for t in w.txns:
    x=int(t[0][1]); y=int(t[1][1])
    if y==key or x==key: types[(x,y)]+=1
extra = sys.argv[2] if len(sys.argv)>2 else ''
if extra:  # add all txns writing/reading another key
    k2=int(extra)
    types=Counter()
    for t in w.txns:
        x=int(t[0][1]); y=int(t[1][1])
        if y in (key,k2) or x in (key,k2): types[(x,y)]+=1
TL = list(types); print('types', dict(types), 'n', sum(types.values()))
def solve(T):
    seen=set()
    cnt0 = tuple(types[t] for t in TL)
    def bound(Wm, Am, cnt):
        b=0
        for k in set(Wm)|set(Am):
            r = sum(c for t,c in zip(TL,cnt) if t[1]==k)
            if r: b=max(b, max(Am.get(k,0),8) + r)
        return b
    def dfs(cnt, Wm, Am, M):
        if sum(cnt)==0: return True
        st=(cnt, tuple(sorted(Wm.items())), tuple(sorted(Am.items())), M)
        if st in seen: return False
        seen.add(st)
        if bound(Wm,Am,cnt) > T: return False
        for idx,(x,y) in enumerate(TL):
            if cnt[idx]==0: continue
            s = 1
            if x in Wm: s = max(s, Wm[x]+1)        # read x at s
            if y in Am: s = max(s, Am[y]+1-8)      # write y at s+8
            if s+8 > T: continue
            W2=dict(Wm); A2=dict(Am)
            A2[x]=max(A2.get(x,0), s)
            W2[y]=max(W2.get(y,0), s+8); A2[y]=max(A2.get(y,0), s+8)
            c=list(cnt); c[idx]-=1
            if dfs(tuple(c), W2, A2, max(M,s+8)): return True
        return False
    return dfs(cnt0, {}, {}, 0), len(seen)
for T in range(20, 40):
    t0=time.time(); ok, ns = solve(T); print('T',T,'feasible' if ok else 'infeasible', ns, round(time.time()-t0,1), flush=True)
    if ok: break
