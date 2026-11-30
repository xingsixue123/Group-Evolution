import sys, random, time, math, pickle
sys.path.insert(0, '/workspace/Scratch'); sys.path.insert(0, '/app')
from core import Fast
from model import pair_weights

def sa_chain(f, Wm, seq, tlimit, T0=1.0, T1=0.05, seed=0, log=False, Lmax=16):
    rng = random.Random(seed); n = len(seq)
    BIG = 10**4
    Wl = [[(Wm[i][j] if (i != j and Wm[i][j] is not None) else -BIG) for j in range(n)] for i in range(n)]
    cur = list(seq); cc = f.cost(cur)
    def chain(s): return sum(Wl[s[k]][s[k+1]] for k in range(n - 1))
    ch = chain(cur)
    best, bc = cur[:], cc
    t0 = time.time(); it = 0; T = T0; nev = 0; nacc = 0
    while True:
        if it & 1023 == 0:
            el = time.time() - t0
            if el > tlimit: break
            T = T0 * (T1 / T0) ** (el / tlimit)
        it += 1
        thr = cc - T * math.log(1.0 - rng.random())   # accept iff new cost <= thr
        r = rng.random()
        if r < 0.7:   # relocate a segment of length 1..3 from i to before position j
            ln = 1 if r < 0.45 else (2 if r < 0.6 else 3)
            i = rng.randrange(n - ln + 1)
            j = rng.randrange(n - ln + 1)   # position in the remaining list
            if j == i: continue
            s = cur
            a = s[i]; z = s[i + ln - 1]
            p = s[i - 1] if i > 0 else None; q = s[i + ln] if i + ln < n else None
            d = 0
            if p is not None: d -= Wl[p][a]
            if q is not None: d -= Wl[z][q]
            if p is not None and q is not None: d += Wl[p][q]
            rest = s[:i] + s[i + ln:]
            u = rest[j - 1] if j > 0 else None; v = rest[j] if j < len(rest) else None
            if u is not None and v is not None: d -= Wl[u][v]
            if u is not None: d += Wl[u][a]
            if v is not None: d += Wl[z][v]
            if 16 + ch + d > thr and Lmax: continue
            new = rest[:j] + s[i:i + ln] + rest[j:]
        else:         # swap
            i = rng.randrange(n); j = rng.randrange(n)
            if i == j: continue
            new = cur[:]; new[i], new[j] = new[j], new[i]
            d = chain(new) - ch
            if 16 + ch + d > thr: continue
        nev += 1
        c = f.cost(new)
        if c <= thr:
            cur, cc, ch = new, c, ch + d; nacc += 1
            if c < bc:
                best, bc = cur[:], c
                if log: print(f'{time.time()-t0:.1f}s it {it} ev {nev} best {bc} T {T:.2f} chain {ch}', flush=True)
    return bc, best, it, nev

if __name__ == '__main__':
    from txn_simulator import Workload
    from workloads import *
    tl, T0, sd = float(sys.argv[1]), float(sys.argv[2]), int(sys.argv[3])
    w = Workload(WORKLOAD_1); f = Fast(w); Wm, _ = pair_weights(w)
    seq = list(range(100)); random.seed(sd); random.shuffle(seq)
    bc, best, it, nev = sa_chain(f, Wm, seq, tl, T0, seed=sd, log=True)
    print('final', bc, w.get_opt_seq_cost(best), 'iters', it, 'evals', nev)
    pickle.dump(best, open(f'sachain_{sd}.pkl', 'wb'))
