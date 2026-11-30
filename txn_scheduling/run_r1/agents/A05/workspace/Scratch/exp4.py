import sys, random, time
sys.path.insert(0, '/app'); sys.path.insert(0, '/workspace/Scratch')
import numpy as np
from txn_simulator import Workload
import workloads as Wk
src = open('/workspace/Scratch/c2/block.py').read().split('def get_best_schedule')[0]
src = src.replace('    C = _np.maximum(MR[None, :], H + T)  # C[g, r]\n    return C.T, MR', '    C = _np.maximum(MR[None, :], H + T)  # C[g, r]\n    return C.T, MR, (H + T).T')
exec(src)
def run(W, L, n, steps, rng, variant):
    order = list(range(n)); rng.shuffle(order); seq = [order[0]]
    for t in order[1:]:
        ic = _insertion_costs(seq, t, W, L); ps = np.flatnonzero(ic == ic.min()); seq.insert(int(ps[rng.randrange(len(ps))]), t)
    cur = _cost(seq, W, L); best, bseq = cur, seq[:]
    ar = np.arange(n); ident = np.zeros((n, n+1), dtype=bool); ident[ar, ar] = True; ident[ar, ar+1] = True
    tu = np.zeros(n, dtype=np.int64); since = 0
    for it in range(1, steps):
        C, MR, HT = _relocate_matrix(seq, W, L); C[ident] = 10**9
        if C.min() >= best: C[tu[np.asarray(seq)] > it, :] = 10**9
        m = C.min(); mask = C == m
        if variant == 'ht':
            h = np.where(mask, HT, 10**9); mask = h == h.min()
        elif variant == 'mr':
            h = np.where(mask, MR[:, None], 10**9); mask = h == h.min()
        cand = np.argwhere(mask); r, g = (int(x) for x in cand[rng.randrange(len(cand))])
        t = seq[r]; seq = seq[:r] + seq[r+1:g] + [t] + seq[g:] if g > r else seq[:g] + [t] + seq[g:r] + seq[r+1:]
        tu[t] = it + 8 + rng.randrange(9); cur = int(m); since += 1
        if cur < best: best, bseq, since = cur, seq[:], 0
        if since > 1000:
            seq = bseq[:]; a = rng.randrange(n-8); seg = seq[a:a+8]; rng.shuffle(seg); seq[a:a+8] = seg; since = 0
    return best
name, variant, seed, steps = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
wl = Workload(getattr(Wk, name)); n = wl.num_txns; W, L, acc = _build(wl)
t0 = time.time(); print(name, variant, seed, 'best', run(W, L, n, steps, random.Random(seed), variant), round(time.time()-t0), 's', flush=True)
