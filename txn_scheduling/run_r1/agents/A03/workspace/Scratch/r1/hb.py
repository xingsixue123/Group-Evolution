import numpy as np, time
from engine2 import batch_cost2 as batch_cost
def all_inserts(cur, a, n):
    # rows: txn at position a moved to position b, b=0..n-1
    rest = np.delete(cur, a)
    out = np.empty((n, n), dtype=cur.dtype)
    for b in range(n):
        out[b, :b] = rest[:b]; out[b, b] = cur[a]; out[b, b+1:] = rest[b:]
    return out
def heatbath(C, seq0, secs, T0, T1, rng, clock=time.time, swaps=False):
    n = C['n']; cur = np.array(seq0, dtype=np.int64)
    cc = int(batch_cost(C, cur[None, :])[0]); best = cc; bseq = cur.copy()
    t0 = clock(); it = 0
    while True:
        frac = (clock() - t0) / secs
        if frac >= 1: break
        T = T0 * (T1 / T0) ** frac
        a = int(rng.integers(n))
        cand = all_inserts(cur, a, n)
        if swaps:
            sw = np.tile(cur, (n, 1)); ar = np.arange(n)
            sw[ar, a] = cur; sw[ar, ar] = cur[a]; sw[ar, a] = cur[ar]
            cand = np.vstack([cand, sw])
        c = batch_cost(C, cand); it += len(c)
        w = np.exp(-(c - c.min()) / T); w /= w.sum()
        f = int(rng.choice(len(c), p=w))
        cur = cand[f]; cc = int(c[f])
        if cc < best: best = cc; bseq = cur.copy()
    return best, bseq, it
