import sys, random, time, math, collections
sys.path.insert(0, '/app'); sys.path.insert(0, '/workspace/Cand/v1')
import initial_program as C
from txn_simulator import Workload
from workloads import WORKLOAD_1
import numpy as np
rng = random.Random(5); w = Workload(WORKLOAD_1); D, L, lb = C._delay_matrix(w); n = 100
seq = C._construct(D, L, n, rng); cur = C._makespan(D, L, seq)
cur, seq = C._iterated_greedy(D, L, seq, cur, time.time() + 60, rng, 4, 10, 0.35, lb)
print('start', cur)
st = collections.Counter(); t0 = time.time()
while time.time() - t0 < 60:
    k = rng.randint(4, 10); rem = set(rng.sample(range(n), k))
    rest = [t for i, t in enumerate(seq) if i not in rem]; out = [seq[i] for i in rem]; rng.shuffle(out)
    for t in out:
        vals, thr = C._insert_all(D, L, rest, t); p = C._best_pos(vals, thr, rng); rest.insert(p, t)
    c = int(vals[p]); st[c - cur] += 1
    if c <= cur or rng.random() < math.exp((cur - c) / 0.35):
        seq, cur = rest, c
print(sorted(st.items()), 'cur', cur)
