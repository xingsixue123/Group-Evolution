import sys, random, time
sys.path.insert(0, '/app'); sys.path.insert(0, '/workspace/Scratch')
import numpy as np
from fast import build_np, cost, insertion_costs, heads
from txn_simulator import Workload
import workloads as Wk

def construct(n, W, L, rng):
    order = list(range(n)); rng.shuffle(order)
    seq = [order[0]]
    for t in order[1:]:
        ic = insertion_costs(seq, t, W, L); m = ic.min()
        ps = np.flatnonzero(ic == m); p = int(ps[rng.randrange(len(ps))])
        seq.insert(p, t)
    return seq

def search(W, L, n, secs, rng):
    seq = construct(n, W, L, rng); cur = cost(np.array(seq), W, L)
    best, bseq = cur, seq[:]; t0 = time.time(); it = 0; last_imp = 0
    while time.time() - t0 < secs:
        it += 1
        i = rng.randrange(n); t = seq.pop(i)
        ic = insertion_costs(seq, t, W, L); m = int(ic.min())
        ps = np.flatnonzero(ic == m); p = int(ps[rng.randrange(len(ps))])
        seq.insert(p, t); cur = m
        if cur < best: best, bseq, last_imp = cur, seq[:], it
        if it - last_imp > 3000:   # kick: restart from best with a random segment shuffle
            seq = bseq[:]; a = rng.randrange(n - 8); seg = seq[a:a+8]; rng.shuffle(seg); seq[a:a+8] = seg
            last_imp = it
    return best, it

for name, secs in [('WORKLOAD_1', 60), ('WORKLOAD_3', 30), ('WORKLOAD_2', 10)]:
    wl = Workload(getattr(Wk, name)); n = wl.num_txns; L, W = build_np(wl)
    for r in range(2):
        b, it = search(W, L, n, secs, random.Random(r))
        print(name, 'run', r, 'best', b, 'iters', it, flush=True)
