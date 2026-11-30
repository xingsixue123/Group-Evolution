import sys, random, math, time
import numpy as np
sys.path.insert(0,'/workspace/Scratch/r1'); sys.path.insert(0,'/app')
from eng import prep, cost
from blk import dmatrix, block_insert_all, heads, tails

def ig(T, lens, K, D, init, deadline, rng, temp=0.3, kmin=3, kmax=10, stats=None):
    n = len(init); la = np.asarray(lens, dtype=np.int64)
    seq = list(init); cur = cost(T, lens, K, seq); best = cur; bseq = seq[:]; it = 0
    while time.time() < deadline:
        it += 1
        k = rng.randint(kmin, kmax)
        r = rng.random()
        if r < 0.4:
            a = rng.randrange(n - k + 1); idx = set(range(a, a + k))
        elif r < 0.7:
            s = heads(T, K, seq); t = tails(T, lens, K, seq); M = max(x + y for x, y in zip(s, t))
            crit = [i for i in range(n) if s[i] + t[i] >= M - 1]
            idx = set(rng.sample(crit, min(k, len(crit))))
        else:
            idx = set(rng.sample(range(n), k))
        R = [seq[i] for i in range(n) if i not in idx]
        out = [seq[i] for i in idx]; rng.shuffle(out)
        for x in out:
            s = heads(T, K, R); t = tails(T, lens, K, R)
            vals, thr = block_insert_all(D, la, R, s, t, [x])
            key = vals * 4096 + thr
            mn = key.min(); c = np.flatnonzero(key == mn); p = int(c[rng.randrange(len(c))])
            R.insert(p, x)
        c = int(vals[p])
        if c <= cur or rng.random() < math.exp((cur - c) / temp):
            seq = R; cur = c
            if c < best: best = c; bseq = seq[:]
    if stats is not None: stats['it'] = it
    return best, bseq

if __name__ == '__main__':
    import workloads, json
    from txn_simulator import Workload
    name = sys.argv[1]; secs = float(sys.argv[2]); seed = int(sys.argv[3]); temp = float(sys.argv[4])
    w = Workload(getattr(workloads, name)); T, L, K = prep(w); n = len(T)
    D = dmatrix(T, n); rng = random.Random(seed)
    init = list(range(n)); rng.shuffle(init); st = {}
    b, s = ig(T, L, K, D, init, time.time() + secs, rng, temp=temp, stats=st)
    print(name, 'IG temp', temp, 'seed', seed, 'best', b, 'check', w.get_opt_seq_cost(s), 'iters', st['it'], flush=True)
    json.dump(s, open(f'/workspace/Scratch/r1/logs/ig_{name}_{seed}_{b}.json', 'w'))
