import sys, random, time, pickle
sys.path.insert(0, '/app'); sys.path.insert(0, '/workspace/Cand/v1')
import initial_program as C
from txn_simulator import Workload
from workloads import WORKLOAD_3
w = Workload(WORKLOAD_3); D, L, lb = C._delay_matrix(w); n = 100
for seed in range(1, 30):
    rng = random.Random(seed)
    seq = C._construct(D, L, n, rng); cur = C._makespan(D, L, seq)
    c, s = C._iterated_greedy(D, L, seq, cur, time.time() + 10, rng, 4, 10, 0.35, lb)
    if c <= 29: break
pickle.dump((c, s), open('w3sol.pkl', 'wb'))
h = C._heads(D, s); print('M', c)
rows = {}
for t, st in zip(s, h):
    ops = w.txns[t]; r = int(ops[0][1]); wk = int(ops[-1][1])
    rows.setdefault(st, []).append(f"{'A' if r<=5 else 'B'}{r}{wk}")
for st in sorted(rows): print(st, ' '.join(sorted(rows[st])))
