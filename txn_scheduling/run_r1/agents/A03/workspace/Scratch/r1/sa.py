import numpy as np, random, math, time
from engine import compile_np
from engine2 import pack, batch_cost2 as batch_cost

def make_moves(cur, B, rng, n, pmix=(0.7, 0.2, 0.1)):
    """returns (B,n) index arrays I such that new = cur[I]"""
    ar = np.arange(n)
    I = np.tile(ar, (B, 1))
    typ = rng.random(B)
    a = rng.integers(0, n, B); b = rng.integers(0, n, B)
    for t in range(B):
        x = int(a[t]); y = int(b[t])
        if typ[t] < pmix[0]:  # relocate x -> y
            if x == y: y = (y + 1) % n
            if x < y:
                I[t, x:y] = ar[x + 1:y + 1]; I[t, y] = x
            else:
                I[t, y + 1:x + 1] = ar[y:x]; I[t, y] = x
        elif typ[t] < pmix[0] + pmix[1]:  # swap
            if x == y: y = (y + 1) % n
            I[t, x] = y; I[t, y] = x
        else:  # block relocate of length L starting at x to new start y
            L = int(rng.integers(2, 5))
            if x + L > n: x = n - L
            rest = np.concatenate([ar[:x], ar[x + L:]])
            y = y % (n - L + 1)
            I[t] = np.concatenate([rest[:y], ar[x:x + L], rest[y:]])
    return cur[I]

def anneal(C, seq0, secs, T0, T1, rng, Bmax=128, Bmin=48, log=False, maxevals=None):
    n = C['n']
    cur = np.array(seq0, dtype=np.int64)
    cc = int(batch_cost(C, cur[None, :])[0])
    best = cc; bseq = cur.copy()
    t0 = time.time(); acc = 0.05; it = 0; nb = 0
    while True:
        el = time.time() - t0
        frac = (it / maxevals) if maxevals else (el / secs)
        if frac >= 1: break
        T = T0 * (T1 / T0) ** frac
        B = int(min(Bmax, max(Bmin, 2.0 / max(acc, 1e-3))))
        cand = make_moves(cur, B, rng, n)
        costs = batch_cost(C, cand)
        u = rng.random(B)
        ok = (costs <= cc) | (u < np.exp(-(costs - cc) / T))
        nb += 1; it += B
        if ok.any():
            f = int(np.argmax(ok))
            cur = cand[f]; cc = int(costs[f])
            acc = 0.9 * acc + 0.1 * (1.0 / (f + 1))
            if cc < best:
                best = cc; bseq = cur.copy()
                if log: print(round(el, 1), best, flush=True)
        else:
            acc = 0.9 * acc + 0.1 * (1.0 / (2 * B))
    return best, bseq, it
