import sys, random, time, collections
sys.path.insert(0, '/app'); sys.path.insert(0, '/workspace/Scratch')
import numpy as np
from txn_simulator import Workload
import workloads as Wk
exec(open('/workspace/Scratch/c2/block.py').read().split('def get_best_schedule')[0])
wl = Workload(Wk.WORKLOAD_1); n = wl.num_txns; W, L, acc = _build(wl)
rng = random.Random(5)
order = list(range(n)); rng.shuffle(order); seq = [order[0]]
for t in order[1:]:
    ic = _insertion_costs(seq, t, W, L); ps = np.flatnonzero(ic == ic.min()); seq.insert(int(ps[rng.randrange(len(ps))]), t)
cur = _cost(seq, W, L); best, bseq = cur, seq[:]
ar = np.arange(n); ident = np.zeros((n, n+1), dtype=bool); ident[ar, ar] = True; ident[ar, ar+1] = True
tu = np.zeros(n, dtype=np.int64); since = 0
for it in range(1, 6000):
    C, MR = _relocate_matrix(seq, W, L); C[ident] = 10**9
    if C.min() >= best: C[tu[np.asarray(seq)] > it, :] = 10**9
    m = C.min(); cand = np.argwhere(C == m); r, g = (int(x) for x in cand[rng.randrange(len(cand))])
    t = seq[r]; seq = seq[:r] + seq[r+1:g] + [t] + seq[g:] if g > r else seq[:g] + [t] + seq[g:r] + seq[r+1:]
    tu[t] = it + 8 + rng.randrange(9); cur = int(m); since += 1
    if cur < best: best, bseq, since = cur, seq[:], 0
    if since > 1000:
        seq = bseq[:]; a = rng.randrange(n-8); seg = seq[a:a+8]; rng.shuffle(seg); seq[a:a+8] = seg; since = 0
print('best', best)
np.save('w1_best_seq.npy', np.array(bseq))
a = np.array(bseq); Wp = W[np.ix_(a, a)]; S = _heads(a, W)
chain = 16 + sum(Wp[k, k+1] for k in range(n-1))
print('chain sum (consecutive only)', chain, 'real', int(S.max()) + 15)
# binding predecessor of each node
gaps = collections.Counter(); w_used = collections.Counter()
for k in range(1, n):
    vals = S[:k] + Wp[:k, k]; m = vals.max()
    if m < 1: gaps['free'] += 1; continue
    preds = np.flatnonzero(vals == m); d = k - preds.max()
    gaps[min(d, 6)] += 1; w_used[int(Wp[preds.max(), k])] += 1
print('distance to binding predecessor (6=6+):', sorted(gaps.items(), key=str))
print('weights of binding edges:', sorted(w_used.items()))
print('S increments:', collections.Counter(np.diff(S).tolist()))
