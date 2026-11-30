import sys, random, time, math
sys.path.insert(0, '/app'); sys.path.insert(0, '/workspace/Scratch')
import numpy as np
from txn_simulator import Workload
import workloads as Wk
exec(open('/workspace/Scratch/c1/block.py').read().split('def get_best_schedule')[0])

def scan(rest, t, W, L):
    rest = np.asarray(rest); S = _heads(rest, W); Q = _tails(rest, W, L)
    M0 = int((S + L[rest] - 1).max())
    H = np.empty(len(rest)+1, dtype=np.int64); H[0] = 1
    H[1:] = np.maximum(np.maximum.accumulate(S + W[rest, t]), 1)
    B = W[t, rest] + Q; T = np.empty(len(rest)+1, dtype=np.int64); T[-1] = L[t]-1
    T[:-1] = np.maximum(np.maximum.accumulate(B[::-1])[::-1], L[t]-1)
    return np.maximum(M0, H+T), M0

def run(W, L, n, iters, rng, variant, T0=1.0, T1=0.05):
    order = list(range(n)); rng.shuffle(order); seq = [order[0]]
    for t in order[1:]:
        ic = _insertion_costs(seq, t, W, L); ps = np.flatnonzero(ic == ic.min())
        seq.insert(int(ps[rng.randrange(len(ps))]), t)
    cur = _cost(seq, W, L); best, bseq = cur, seq[:]; since = 0; crit = None
    for it in range(iters):
        if variant in ('crit', 'critsa') and rng.random() < 0.7:
            if crit is None:
                a = np.asarray(seq); S = _heads(a, W); Q = _tails(a, W, L)
                crit = np.flatnonzero(S + Q == cur)
            i = int(crit[rng.randrange(len(crit))])
        else:
            i = rng.randrange(n)
        t = seq.pop(i)
        ic, M0 = scan(seq, t, W, L)
        if variant in ('sa', 'critsa'):
            T = T0 * (T1 / T0) ** (it / iters)
            e = np.exp(-(ic - ic.min()) / T); e /= e.sum()
            p = int(np.searchsorted(np.cumsum(e), rng.random()))
            p = min(p, len(ic) - 1)
        else:
            ps = np.flatnonzero(ic == ic.min()); p = int(ps[rng.randrange(len(ps))])
        seq.insert(p, t); new = int(ic[p])
        if new != cur or p != i: crit = None
        cur = new; since += 1
        if cur < best: best, bseq, since = cur, seq[:], 0
        if variant in ('base', 'crit') and since > 3000:
            seq = bseq[:]; a = rng.randrange(n-8); seg = seq[a:a+8]; rng.shuffle(seg); seq[a:a+8] = seg
            cur = _cost(seq, W, L); since = 0; crit = None
    return best

if __name__ == '__main__':
    name, variant, seed, iters = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
    extra = [float(x) for x in sys.argv[5:]]
    wl = Workload(getattr(Wk, name)); n = wl.num_txns; W, L, acc = _build(wl)
    t0 = time.time(); b = run(W, L, n, iters, random.Random(seed), variant, *extra)
    print(name, variant, extra, seed, 'best', b, 'secs', round(time.time()-t0), flush=True)
