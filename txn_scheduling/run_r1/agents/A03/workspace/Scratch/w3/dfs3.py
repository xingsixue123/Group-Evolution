import sys, time, random
sys.path.insert(0,'/app')
from txn_simulator import Workload
from workloads import WORKLOAD_3
sys.setrecursionlimit(10000)
M = int(sys.argv[1]); seed = int(sys.argv[2]) if len(sys.argv) > 2 else 0
LIMIT = float(sys.argv[3]) if len(sys.argv) > 3 else 600
wl = Workload(WORKLOAD_3)
types = {}
for j, ops in enumerate(wl.txns):
    (o1,k1,p1,L),(o2,k2,p2,_) = ops
    assert o1=='r' and o2=='w' and p1==1 and p2==9 and L==9
    types.setdefault((int(k1)-1, int(k2)-1), []).append(j)
TL = list(types.keys()); NT = len(TL)
cnt = [len(types[t]) for t in TL]
R = [t[0] for t in TL]; Wk = [t[1] for t in TL]
conf = [[(Wk[a]==Wk[b]) or (Wk[a]==R[b]) or (R[a]==Wk[b]) for b in range(NT)] for a in range(NT)]
SMAX = M - 8
NEG = -100
mw = [NEG]*10; ma = [NEG]*10
cw = [0]*10; cr = [0]*10
for t in range(NT):
    cw[Wk[t]] += cnt[t]; cr[R[t]] += cnt[t]
seen = set(); nodes = [0]; path = []
rnd = random.Random(seed)
t0 = time.time()
class Timeout(Exception): pass
def dfs(left, prev):
    nodes[0] += 1
    if left == 0: return True
    if (nodes[0] & 0xFFFF) == 0 and time.time() - t0 > LIMIT: raise Timeout
    for k in range(10):
        if cw[k] and ma[k] + cw[k] > M: return False
        if cr[k] and mw[k] + 9 > M: return False
    key = (tuple(cnt), tuple(mw), tuple(ma))
    if key in seen: return False
    seen.add(key)
    cands = []
    for t in range(NT):
        if cnt[t] == 0: continue
        r = R[t]; w = Wk[t]
        s = mw[r] + 1
        v = ma[w] - 7
        if v > s: s = v
        if s < 1: s = 1
        if s > SMAX: return False      # frontier only grows: t can never be placed
        if prev >= 0 and t < prev and not conf[prev][t]: continue
        cands.append((s, rnd.random(), t))
    cands.sort()
    for s, _, t in cands:
        r = R[t]; w = Wk[t]
        old = (mw[w], ma[w], ma[r])
        if s > ma[r]: ma[r] = s
        e = s + 8
        if e > ma[w]: ma[w] = e
        if e > mw[w]: mw[w] = e
        cnt[t] -= 1; cw[w] -= 1; cr[r] -= 1; path.append(t)
        if dfs(left - 1, t): return True
        path.pop(); cnt[t] += 1; cw[w] += 1; cr[r] += 1
        mw[w], ma[w], ma[r] = old
    return False
try:
    ok = dfs(100, -1)
    print('M', M, 'feasible' if ok else 'INFEASIBLE (exhaustive)', 'nodes', nodes[0], 'time', round(time.time()-t0,1))
    if ok:
        pools = {t: list(types[TL[t]]) for t in range(NT)}
        seq = [pools[t].pop() for t in path]
        print('check', wl.get_opt_seq_cost(seq), seq)
except Timeout:
    print('M', M, 'timeout', 'nodes', nodes[0], 'seen', len(seen))
