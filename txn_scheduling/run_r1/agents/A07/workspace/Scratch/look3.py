import random, sys
from fe import *
from srch import neh, sa
rng = random.Random(int(sys.argv[1])); w = Workload(WORKLOAD_3); D, L = build(w)
seq = neh(D, L, 100, rng); b, bs, it = sa(D, L, seq, float(sys.argv[2]), rng, 2.0, 0.1)
s = heads(D, L, bs)
print('M', b)
out=[]
for t, st in zip(bs, s):
    ops = w.txns[t]; r = int(ops[0][1]); wk = int(ops[-1][1])
    out.append(f"{'A' if r<=5 else 'B'}{r}>{wk}@{st}")
print(' '.join(out))
