import sys, random
sys.path.insert(0, '/workspace/Scratch'); sys.path.insert(0, '/app')
from model import *
import numpy as np
w = Workload(WORKLOAD_1); n = w.num_txns
W, lens = pair_weights(w)
A = np.array([[W[i][j] if i != j else 0 for j in range(n)] for i in range(n)])
def chain(seq): return sum(A[seq[k], seq[k+1]] for k in range(n-1))
def mk(seq):
    st = np.zeros(n, dtype=int); best = 0
    for idx, j in enumerate(seq):
        s = 1
        if idx: s = max(1, int((st[seq[:idx]] + A[seq[:idx], j]).max()))
        st[j] = s
    return int(max(st[j] + 15 for j in seq))
random.seed(1)
res = []
for rep in range(6):
    seq = list(range(n)); random.shuffle(seq)
    # or-opt relocations on chain sum, first improvement, until local opt; with random kicks
    cur = chain(seq); bestc, bests = cur, seq[:]
    for it in range(40):
        improved = True
        while improved:
            improved = False
            for a in range(n):
                for L in (1, 2, 3):
                    if a + L > n: continue
                    blk = seq[a:a+L]; rest = seq[:a] + seq[a+L:]
                    for b in range(len(rest)+1):
                        cand = rest[:b] + blk + rest[b:]
                        c = chain(cand)
                        if c < cur:
                            seq, cur, improved = cand, c, True; break
                    if improved: break
                if improved: break
        if cur < bestc: bestc, bests = cur, seq[:]
        seq = bests[:]
        for _ in range(3):
            i, j = random.sample(range(n), 2); seq[i], seq[j] = seq[j], seq[i]
        cur = chain(seq)
    res.append((16 + bestc, mk(bests)))
    print('chain-sum LB of order', 16 + bestc, 'actual makespan', mk(bests), flush=True)
