import sys, random, time, math
sys.path.insert(0, '/workspace/Scratch'); sys.path.insert(0, '/app')
from model import pair_weights
from core import Fast
from txn_simulator import Workload
from workloads import *
w = Workload(WORKLOAD_1); Wm, _ = pair_weights(w); n = 100; f = Fast(w)
Wl = [[(Wm[i][j] if i != j else 0) for j in range(n)] for i in range(n)]
def chain(s): return sum(Wl[s[k]][s[k+1]] for k in range(n - 1))
sd = int(sys.argv[1]); tl = float(sys.argv[2]); rng = random.Random(sd)
cur = list(range(n)); rng.shuffle(cur); ch = chain(cur); best = ch; bs = cur[:]
t0 = time.time(); it = 0; T0, T1 = 2.0, 0.05; T = T0
while True:
    if it & 4095 == 0:
        el = time.time() - t0
        if el > tl: break
        T = T0 * (T1 / T0) ** (el / tl)
    it += 1
    ln = rng.choice((1, 1, 1, 2, 3))
    i = rng.randrange(n - ln + 1); j = rng.randrange(n - ln + 1)
    if i == j: continue
    s = cur; a = s[i]; z = s[i + ln - 1]
    p = s[i - 1] if i > 0 else None; q = s[i + ln] if i + ln < n else None
    d = 0
    if p is not None: d -= Wl[p][a]
    if q is not None: d -= Wl[z][q]
    if p is not None and q is not None: d += Wl[p][q]
    rest = s[:i] + s[i + ln:]
    u = rest[j - 1] if j > 0 else None; v = rest[j] if j < len(rest) else None
    if u is not None and v is not None: d -= Wl[u][v]
    if u is not None: d += Wl[u][a]
    if v is not None: d += Wl[z][v]
    if d <= 0 or rng.random() < math.exp(-d / T):
        cur = rest[:j] + s[i:i + ln] + rest[j:]; ch += d
        if ch < best: best, bs = ch, cur[:]
print('seed', sd, 'best chain', best, '-> 16+chain', 16 + best, 'actual makespan of that order', f.cost(bs), 'iters', it)
