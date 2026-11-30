import sys, random, time, math
sys.path.insert(0, '/workspace/Scratch'); sys.path.insert(0, '/app')
from core import Fast, Batch
import numpy as np

def best_insert(b, seq, x, rng):
    mk = b.insert_scan(seq, x)
    m = mk.min(); pos = np.flatnonzero(mk == m)
    p = int(pos[rng.randrange(len(pos))])
    seq.insert(p, x)
    return int(m)

def ig(w, seq, tlimit, d=4, T=0.5, seed=0, log=False):
    rng = random.Random(seed)
    f = Fast(w); b = Batch(f)
    cur = list(seq); cc = f.cost(cur); best, bc = cur[:], cc
    t0 = time.time(); it = 0
    while time.time() - t0 < tlimit:
        it += 1
        s = cur[:]
        rem = rng.sample(s, d)
        for x in rem: s.remove(x)
        for x in rem: c = best_insert(b, s, x, rng)
        if c <= cc or rng.random() < math.exp(-(c - cc) / T):
            cur, cc = s, c
            if c < bc:
                best, bc = s[:], c
                if log: print(f'{time.time()-t0:.1f}s it {it} best {bc}', flush=True)
    return bc, best, it

if __name__ == '__main__':
    from txn_simulator import Workload
    from workloads import *
    from beam_probe import beam
    import beam_probe
    wi = int(sys.argv[1]); tl = float(sys.argv[2]); d = int(sys.argv[3]); T = float(sys.argv[4])
    w = Workload([WORKLOAD_1, WORKLOAD_2, WORKLOAD_3][wi])
    seq = list(range(w.num_txns)); random.shuffle(seq)
    bc, best, it = ig(w, seq, tl, d, T, seed=int(sys.argv[5]) if len(sys.argv) > 5 else 0, log=True)
    print('final', bc, w.get_opt_seq_cost(best), 'iters', it)
