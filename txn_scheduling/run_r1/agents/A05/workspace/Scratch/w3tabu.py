import sys, random, time, itertools
sys.path.insert(0, '/app'); sys.path.insert(0, '/workspace/Scratch')
import numpy as np
from txn_simulator import Workload
import workloads as Wk
exec(open('/workspace/Scratch/c2/block.py').read().split('def get_best_schedule')[0])
wl = Workload(Wk.WORKLOAD_3); n = wl.num_txns; W, L, acc = _build(wl)
first = [wl.txns[t][0][1] for t in range(n)]; last = [wl.txns[t][-1][1] for t in range(n)]
keys = sorted(set(first) | set(last))
def order_from(rank, rng):
    l1 = [t for t in range(n) if rank[first[t]] < rank[last[t]]]
    l2 = [t for t in range(n) if rank[first[t]] >= rank[last[t]]]
    rng.shuffle(l1); rng.shuffle(l2)
    l1.sort(key=lambda t: -rank[first[t]]); l2.sort(key=lambda t: rank[first[t]])
    return l1 + l2
def tabu(seq, steps, rng):
    cur = _cost(seq, W, L); best, bseq = cur, seq[:]
    ar = np.arange(n); ident = np.zeros((n, n+1), dtype=bool); ident[ar, ar] = True; ident[ar, ar+1] = True
    tu = np.zeros(n, dtype=np.int64); since = 0
    for it in range(1, steps):
        C, _ = _relocate_matrix(seq, W, L); C[ident] = 10**9
        if C.min() >= best: C[tu[np.asarray(seq)] > it, :] = 10**9
        m = C.min(); cand = np.argwhere(C == m); r, g = (int(x) for x in cand[rng.randrange(len(cand))])
        t = seq[r]; seq = seq[:r] + seq[r+1:g] + [t] + seq[g:] if g > r else seq[:g] + [t] + seq[g:r] + seq[r+1:]
        tu[t] = it + 8 + rng.randrange(9); cur = int(m); since += 1
        if cur < best: best, bseq, since = cur, seq[:], 0
        if since > 500:
            seq = bseq[:]; a = rng.randrange(n-8); seg = seq[a:a+8]; rng.shuffle(seg); seq[a:a+8] = seg; since = 0
    return best, bseq
rng = random.Random(int(sys.argv[1]))
t0 = time.time()
perm = keys[:]; rng.shuffle(perm); rank = {k: i for i, k in enumerate(perm)}
c = min(_cost(order_from(rank, rng), W, L) for _ in range(5))
improved = True
while improved:
    improved = False
    for a, b in itertools.combinations(keys, 2):
        r2 = dict(rank); r2[a], r2[b] = r2[b], r2[a]
        bc = min(_cost(order_from(r2, rng), W, L) for _ in range(5))
        if bc < c: c, rank, improved = bc, r2, True
starts = sorted((_cost(s, W, L), s) for s in (order_from(rank, rng) for _ in range(200)))
print('seed', sys.argv[1], 'rank start', starts[0][0], round(time.time()-t0), 's', flush=True)
b, bs = tabu(starts[0][1], 4000, rng)
print('seed', sys.argv[1], 'after tabu', b, round(time.time()-t0), 's', flush=True)
a = np.asarray(bs); S = _heads(a, W)
import collections
print('start-time histogram', sorted(collections.Counter(S.tolist()).items()))
# per txn: layer = number of +9 (WR) edges on its tightest path
for k in range(n):
    t = bs[k]
    if S[k] >= 10 and False: pass
wr = 0
for k in range(n):
    for m in range(k):
        if W[bs[m], bs[k]] == 9: wr += 1
print('WR-oriented pairs', wr)
types = collections.defaultdict(list)
for k in range(n): types[(first[bs[k]], last[bs[k]])].append(int(S[k]))
print(sorted(types.items(), key=lambda kv: min(kv[1])))
