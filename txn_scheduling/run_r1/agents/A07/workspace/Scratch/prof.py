import sys, random, time
import numpy as np
sys.path.insert(0, '/app'); sys.path.insert(0, '/workspace/Cand/v1')
import initial_program as C
from txn_simulator import Workload
from workloads import WORKLOAD_1
w = Workload(WORKLOAD_1); D, L, lb = C._delay_matrix(w)
rng = random.Random(1); seq = rng.sample(range(100), 99); t = [x for x in range(100) if x not in seq][0]
def tm(f, k=2000):
    t0 = time.perf_counter()
    for _ in range(k): f()
    return (time.perf_counter() - t0) / k * 1e6
print('insert_all us', tm(lambda: C._insert_all(D, L, seq, t)))
print('heads us', tm(lambda: C._heads(D, seq)))
print('tails us', tm(lambda: C._tails(D, L, seq)))
print('gather us', tm(lambda: D[np.ix_(seq, seq)].T.copy()))
# pure python heads
Dl = D.tolist()
def heads_py(seq):
    s = []
    for i, v in enumerate(seq):
        best = 1
        for j in range(i):
            x = s[j] + Dl[seq[j]][v]
            if x > best: best = x
        s.append(best)
    return s
print('heads py us', tm(lambda: heads_py(seq), 200))
# column-wise numpy: s known up to i, process via maximum.accumulate trick? forward relaxation
def heads_fw(seq):
    Dp = D[np.ix_(seq, seq)]
    n = len(seq); s = np.ones(n, dtype=np.int64)
    for i in range(n - 1):
        np.maximum(s[i+1:], s[i] + Dp[i, i+1:], out=s[i+1:])
    return s
assert (heads_fw(seq) == C._heads(D, seq)).all()
print('heads fw us', tm(lambda: heads_fw(seq)))
