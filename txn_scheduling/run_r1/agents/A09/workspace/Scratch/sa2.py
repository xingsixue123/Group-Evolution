import sys, random, time, math
sys.path.insert(0, '/workspace/Scratch'); sys.path.insert(0, '/app')
from core import Fast

def energy(f, s, mode, a):
    mk, ends = f.cost_parts(s)
    if mode == 0: return mk, mk
    if mode == 1: return mk + a * sum(ends) / len(ends), mk
    if mode == 2:  # count of txns ending in last 3 slots
        return mk + a * sum(1 for e in ends if e >= mk - 2) / len(ends), mk
    if mode == 3:  # sum of squares of end positions near top
        return mk + a * sum(math.exp(e - mk) for e in ends) / 10, mk

def sa(f, seq, tlimit, T0, T1, mode, a, seed=0, log=False):
    rng = random.Random(seed); n = len(seq)
    cur = list(seq); ce, cm = energy(f, cur, mode, a); best, bm = cur[:], cm
    t0 = time.time(); it = 0; T = T0
    while True:
        if it & 255 == 0:
            el = time.time() - t0
            if el > tlimit: break
            T = T0 * (T1 / T0) ** (el / tlimit)
        it += 1
        r = rng.random(); s = cur[:]
        i = rng.randrange(n); j = rng.randrange(n)
        if r < 0.5:
            x = s.pop(i); s.insert(j, x)
        elif r < 0.8:
            s[i], s[j] = s[j], s[i]
        else:
            a_, b_ = min(i, j), max(i, j); L = rng.randint(2, 6)
            blk = s[a_:a_+L]; del s[a_:a_+L]; k = rng.randrange(len(s) + 1); s[k:k] = blk
        e, m = energy(f, s, mode, a)
        if e <= ce or rng.random() < math.exp(-(e - ce) / T):
            cur, ce, cm = s, e, m
            if m < bm:
                best, bm = s[:], m
                if log: print(f'{time.time()-t0:.1f}s it {it} best {bm} T {T:.2f}', flush=True)
    return bm, best, it

if __name__ == '__main__':
    from txn_simulator import Workload
    from workloads import *
    wi, tl, T0, mode, a, sd = int(sys.argv[1]), float(sys.argv[2]), float(sys.argv[3]), int(sys.argv[4]), float(sys.argv[5]), int(sys.argv[6])
    w = Workload([WORKLOAD_1, WORKLOAD_2, WORKLOAD_3][wi]); f = Fast(w)
    seq = list(range(w.num_txns)); random.seed(sd); random.shuffle(seq)
    bm, best, it = sa(f, seq, tl, T0, 0.05, mode, a, seed=sd, log=False)
    print('final', bm, w.get_opt_seq_cost(best), 'iters', it, 'mode', mode, 'a', a)
