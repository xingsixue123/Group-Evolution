import sys, random, time
sys.path.insert(0, '/app'); sys.path.insert(0, '/workspace/Scratch')
from txn_simulator import Workload
import workloads as W
from model import build
import numpy as np
wl = Workload(W.WORKLOAD_1); n = wl.num_txns
L, w = build(wl)
Wm = np.array([[0 if x is None else x for x in row] for row in w], dtype=np.int64)
def chain(seq): return 16 + sum(Wm[seq[k], seq[k+1]] for k in range(n-1))
def real(seq):
    S = np.zeros(n, dtype=np.int64); idx = np.array(seq)
    for k in range(n):
        j = seq[k]
        S[k] = 1 if k == 0 else max(1, int((S[:k] + Wm[idx[:k], j]).max()))
    return int(S.max()) + 15
# Or-opt local search on chain cost
def oropt(seq):
    best = chain(seq); improved = True
    while improved:
        improved = False
        for seg in (1, 2, 3):
            for a in range(n - seg + 1):
                blk = seq[a:a+seg]; rest = seq[:a] + seq[a+seg:]
                for b in range(len(rest) + 1):
                    if b == a: continue
                    cand = rest[:b] + blk + rest[b:]
                    c = chain(cand)
                    if c < best: best, seq, improved = c, cand, True; break
                if improved: break
            if improved: break
    return best, seq
random.seed(1)
for r in range(3):
    seq = list(range(n)); random.shuffle(seq)
    t = time.time(); c, seq = oropt(seq)
    print('chain', c, 'real', real(seq), 'secs', round(time.time() - t, 1))
for r in range(3):
    seq = list(range(n)); random.shuffle(seq); print('random: chain', chain(seq), 'real', real(seq))
