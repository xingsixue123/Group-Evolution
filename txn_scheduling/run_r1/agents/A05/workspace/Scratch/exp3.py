import sys, random, time, math
sys.path.insert(0, '/app'); sys.path.insert(0, '/workspace/Scratch')
import numpy as np
from txn_simulator import Workload
import workloads as Wk
from nbhd import relocate_matrix, apply_move
exec(open('/workspace/Scratch/c1/block.py').read().split('def get_best_schedule')[0])

def construct(n, W, L, rng):
    order = list(range(n)); rng.shuffle(order); seq = [order[0]]
    for t in order[1:]:
        ic = _insertion_costs(seq, t, W, L); ps = np.flatnonzero(ic == ic.min())
        seq.insert(int(ps[rng.randrange(len(ps))]), t)
    return seq

def run(W, L, n, steps, rng, variant, par):
    seq = construct(n, W, L, rng); cur = _cost(seq, W, L); best, bseq = cur, seq[:]
    tabu = np.zeros(n, dtype=np.int64); since = 0
    ident = np.zeros((n, n+1), dtype=bool); ar = np.arange(n); ident[ar, ar] = True; ident[ar, ar+1] = True
    for it in range(steps):
        C, MR = relocate_matrix(seq, W, L)
        C = C.astype(np.float64); C[ident] = np.inf
        if variant == 'steep':
            m = C.min()
            if m > cur: m = cur
            cand = np.argwhere(C == m)
            if len(cand) == 0: cand = np.argwhere(C == C.min())
        elif variant == 'tabu':
            seqa = np.asarray(seq)
            tb = tabu[seqa] > it
            Ct = C.copy(); Ct[tb, :] = np.inf
            asp = C.min()
            if asp < best: Ct = C  # aspiration
            m = Ct.min(); cand = np.argwhere(Ct == m)
        elif variant == 'sa':
            T = par[0] * (par[1] / par[0]) ** (it / steps)
            E = np.exp(-(C - cur) / T); E[~np.isfinite(C)] = 0
            flat = np.cumsum(E.ravel()); x = rng.random() * flat[-1]
            idx = int(np.searchsorted(flat, x)); cand = [divmod(idx, n+1)]
        r, g = cand[rng.randrange(len(cand))]
        t = seq[r]; seq = apply_move(seq, int(r), int(g)); cur = int(C[r, g])
        tabu[t] = it + int(par[0]) + rng.randrange(int(par[1]) + 1) if variant == 'tabu' else 0
        since += 1
        if cur < best: best, bseq, since = cur, seq[:], 0
        if variant in ('steep', 'tabu') and since > par[2 if variant == 'tabu' else 0]:
            seq = bseq[:]; a = rng.randrange(n-8); seg = seq[a:a+8]; rng.shuffle(seg); seq[a:a+8] = seg
            cur = _cost(seq, W, L); since = 0
    return best

if __name__ == '__main__':
    name, variant, seed, steps = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
    par = [float(x) for x in sys.argv[5:]]
    wl = Workload(getattr(Wk, name)); n = wl.num_txns; W, L, acc = _build(wl)
    t0 = time.time(); b = run(W, L, n, steps, random.Random(seed), variant, par)
    print(name, variant, par, seed, 'best', b, 'secs', round(time.time()-t0), flush=True)
