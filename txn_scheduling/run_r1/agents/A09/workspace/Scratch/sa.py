import sys, random, time, math
sys.path.insert(0, '/workspace/Scratch'); sys.path.insert(0, '/app')
from core import Fast

def sa(f, seq, tlimit, T0=2.0, T1=0.05, seed=0, log=False):
    rng = random.Random(seed); n = len(seq)
    cur = list(seq); cc = f.cost(cur); best, bc = cur[:], cc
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
            a, b = min(i, j), max(i, j); L = rng.randint(2, 6)
            blk = s[a:a+L]; del s[a:a+L]; k = rng.randrange(len(s) + 1); s[k:k] = blk
        c = f.cost(s)
        if c <= cc or rng.random() < math.exp(-(c - cc) / T):
            cur, cc = s, c
            if c < bc:
                best, bc = s[:], c
                if log: print(f'{time.time()-t0:.1f}s it {it} best {bc} T {T:.2f}', flush=True)
    return bc, best, it

if __name__ == '__main__':
    from txn_simulator import Workload
    from workloads import *
    wi = int(sys.argv[1]); tl = float(sys.argv[2]); T0 = float(sys.argv[3])
    w = Workload([WORKLOAD_1, WORKLOAD_2, WORKLOAD_3][wi]); f = Fast(w)
    seq = list(range(w.num_txns)); random.seed(int(sys.argv[4])); random.shuffle(seq)
    bc, best, it = sa(f, seq, tl, T0, seed=int(sys.argv[4]), log=True)
    print('final', bc, w.get_opt_seq_cost(best), 'iters', it)
