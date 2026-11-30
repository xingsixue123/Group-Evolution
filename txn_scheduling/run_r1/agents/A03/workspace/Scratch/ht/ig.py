import numpy as np, random, math, time
from ht import *
def best_insert(W, L, R, x, rnd):
    S, T, M0 = heads_tails(W, L, R)
    c = insert_costs(W, L, R, S, T, M0, [x])[0]
    mn = c.min(); pos = np.flatnonzero(c == mn)
    b = int(pos[rnd.randrange(len(pos))])
    R.insert(b, x)
    return int(mn)
def ig(W, L, secs, rnd, T0=1.0, T1=0.1, qlo=2, qhi=8, clock=time.time, seq0=None, lb=0, log=None):
    n = len(L)
    if seq0 is None:
        order = list(range(n)); rnd.shuffle(order)
        R = []
        for x in order: best_insert(W, L, R, x, rnd)
    else: R = list(seq0)
    cur = cost(W, L, R); best = cur; bseq = R[:]
    t0 = clock(); it = 0
    while best > lb:
        el = clock() - t0
        if el > secs: break
        Tm = T0 * (T1 / T0) ** (el / secs)
        it += 1
        q = rnd.randint(qlo, qhi)
        if rnd.random() < 0.5:
            idx = set(rnd.sample(range(n), q))
        else:
            a = rnd.randrange(n - q + 1); idx = set(range(a, a + q))
        rem = [R[i] for i in idx]; P = [R[i] for i in range(n) if i not in idx]
        rnd.shuffle(rem)
        c = None
        for x in rem: c = best_insert(W, L, P, x, rnd)
        if c <= cur or rnd.random() < math.exp((cur - c) / Tm):
            R = P; cur = c
            if c < best:
                best = c; bseq = R[:]
                if log: log(el, best)
    return best, bseq, it
