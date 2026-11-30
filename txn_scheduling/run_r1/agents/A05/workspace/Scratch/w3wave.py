import sys, random, time, math
sys.path.insert(0, '/app'); sys.path.insert(0, '/workspace/Scratch')
import numpy as np
from txn_simulator import Workload
import workloads as Wk
exec(open('/workspace/Scratch/c2/block.py').read().split('def get_best_schedule')[0])
wl = Workload(Wk.WORKLOAD_3); n = wl.num_txns; W, L, acc = _build(wl)
first = [wl.txns[t][0][1] for t in range(n)]; last = [wl.txns[t][-1][1] for t in range(n)]
keys = sorted(set(first) | set(last)); K = len(keys); kid = {k: i for i, k in enumerate(keys)}
fr = [kid[k] for k in first]; la = [kid[k] for k in last]
rng = random.Random(int(sys.argv[1])); iters = int(sys.argv[2])
def build(wave, r1, r2, tie):
    w1 = [t for t in range(n) if wave[t] == 0]; w2 = [t for t in range(n) if wave[t] == 1]
    w1.sort(key=lambda t: (-r1[fr[t]], tie[t])); w2.sort(key=lambda t: (-r2[fr[t]], tie[t]))
    return w1 + w2
r1 = list(range(K)); rng.shuffle(r1); r2 = [K - 1 - x for x in r1]
wave = [0 if r1[fr[t]] < r1[la[t]] else 1 for t in range(n)]
tie = [rng.random() for _ in range(n)]
cur = _cost(build(wave, r1, r2, tie), W, L); best = cur; t0 = time.time()
for it in range(iters):
    T = 1.5 * (0.05 / 1.5) ** (it / iters)
    mv = rng.random(); old = None
    if mv < 0.4:
        t = rng.randrange(n); old = ('w', t, wave[t]); wave[t] ^= 1
    elif mv < 0.6:
        a, b = rng.sample(range(K), 2); old = ('r1', a, b); r1[a], r1[b] = r1[b], r1[a]
    elif mv < 0.8:
        a, b = rng.sample(range(K), 2); old = ('r2', a, b); r2[a], r2[b] = r2[b], r2[a]
    else:
        t = rng.randrange(n); old = ('t', t, tie[t]); tie[t] = rng.random()
    c = _cost(build(wave, r1, r2, tie), W, L)
    if c <= cur or rng.random() < math.exp(-(c - cur) / T):
        cur = c
        if c < best: best = c
    else:
        if old[0] == 'w': wave[old[1]] = old[2]
        elif old[0] == 'r1': r1[old[1]], r1[old[2]] = r1[old[2]], r1[old[1]]
        elif old[0] == 'r2': r2[old[1]], r2[old[2]] = r2[old[2]], r2[old[1]]
        else: tie[old[1]] = old[2]
print('seed', sys.argv[1], 'wave-SA best', best, round(time.time() - t0), 's', flush=True)
