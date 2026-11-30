import sys, random, pickle, collections
sys.path.insert(0, '/workspace/Scratch'); sys.path.insert(0, '/app')
from model import pair_weights
from ig import ig
from txn_simulator import Workload
from workloads import *
w = Workload(WORKLOAD_1)
seq = list(range(100)); random.seed(5); random.shuffle(seq)
bc, best, it = ig(w, seq, 150, 4, 0.5, seed=5)
pickle.dump(best, open('w1_good.pkl', 'wb'))
W, lens = pair_weights(w)
st = {}; arg = {}
for idx, j in enumerate(best):
    s = 1; a = None
    for u in range(idx):
        i = best[u]; v = st[i] + W[i][j]
        if v > s: s, a = v, idx - u
        elif v == s and a is not None: a = min(a, idx - u)
    st[j] = s; arg[j] = a
print('mk', bc, 'binding-distance histogram', sorted(collections.Counter(arg.values()).items(), key=lambda x: (x[0] is None, x[0] or 0)))
# critical path from the end
endj = max(best, key=lambda j: st[j]); print('last start', st[endj])
gaps = [st[best[i+1]] - st[best[i]] for i in range(99)]
print('start gaps', sorted(collections.Counter(gaps).items()))
