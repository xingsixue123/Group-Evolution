import sys, random, time, math
import numpy as np
sys.path.insert(0, '/app'); sys.path.insert(0, '/workspace/Cand/v1')
import initial_program as C
from txn_simulator import Workload
from workloads import WORKLOAD_1, WORKLOAD_2, WORKLOAD_3
def ls(D, L, seq, rng, passes):
    n = len(seq)
    for _ in range(passes):
        order = seq[:]; rng.shuffle(order); improved = False
        for t in order:
            i = seq.index(t); rest = seq[:i] + seq[i+1:]
            vals, thr = C._insert_all(D, L, rest, t)
            key = vals * 4096 + thr
            if key[i] > key.min(): improved = True
            p = C._best_pos(vals, thr, rng)
            seq = rest[:p] + [t] + rest[p:]
        if not improved: break
    return int(vals[p]), seq
def igls(D, L, seq, cur, secs, rng, kmin, kmax, temp, lb, passes):
    n = len(seq); best, bseq = cur, seq[:]; t0 = time.time(); it = 0; hist = []
    while time.time() - t0 < secs and best > lb:
        it += 1; k = rng.randint(kmin, kmax)
        rem = set(rng.sample(range(n), k))
        rest = [t for i, t in enumerate(seq) if i not in rem]; out = [seq[i] for i in rem]; rng.shuffle(out)
        for t in out:
            vals, thr = C._insert_all(D, L, rest, t); p = C._best_pos(vals, thr, rng); rest.insert(p, t)
        c, rest = ls(D, L, rest, rng, passes)
        if c <= cur or rng.random() < math.exp((cur - c) / temp):
            seq, cur = rest, c
            if c < best: best, bseq = c, seq[:]; hist.append((round(time.time()-t0), c))
    return best, bseq, it, hist
if __name__ == '__main__':
    W = {'1': WORKLOAD_1, '2': WORKLOAD_2, '3': WORKLOAD_3}[sys.argv[1]]
    secs, seed, T, kmin, kmax, passes = float(sys.argv[2]), int(sys.argv[3]), float(sys.argv[4]), int(sys.argv[5]), int(sys.argv[6]), int(sys.argv[7])
    rng = random.Random(seed); w = Workload(W); D, L, lb = C._delay_matrix(w); n = w.num_txns
    seq = C._construct(D, L, n, rng); cur = C._makespan(D, L, seq)
    b, bs, it, hist = igls(D, L, seq, cur, secs, rng, kmin, kmax, T, lb, passes)
    assert w.get_opt_seq_cost(bs) == b
    print(sys.argv[1:], 'igls', b, 'it', it, hist[-4:])
