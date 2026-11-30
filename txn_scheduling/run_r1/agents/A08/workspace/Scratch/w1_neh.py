import sys, random, time; sys.path.insert(0,'/workspace/Scratch')
from model import *; from fast import *
wi = int(sys.argv[1]); random.seed(int(sys.argv[2]))
w = Workload(WLS[wi]); L, lag = build(w); n = w.num_txns
A, Lv = lagmat(L, lag)
# NEH: order by descending "difficulty" (sum of min lags), insert at best position
order = list(range(n)); random.shuffle(order)
seq = []
for j in order:
    best=None
    for p in range(len(seq)+1):
        c = cost(seq[:p]+[j]+seq[p:], A, Lv)
        if best is None or c < best[0]: best=(c,p)
    seq.insert(best[1], j)
c = cost(seq, A, Lv); print('NEH', c, w.get_opt_seq_cost(seq), flush=True)
# relocate LS
t0=time.time(); improved=True
while improved and time.time()-t0 < 240:
    improved=False
    for j in random.sample(range(n), n):
        rest=[x for x in seq if x!=j]
        bc, bp = c, None
        for p in range(n):
            cc = cost(rest[:p]+[j]+rest[p:], A, Lv)
            if cc < bc: bc, bp = cc, p
        if bp is not None:
            seq = rest[:bp]+[j]+rest[bp:]; c = bc; improved=True
print('relocate LS', c, w.get_opt_seq_cost(seq), round(time.time()-t0), flush=True)
s = starts(seq, A)
# critical path analysis
S = np.asarray(seq); end = s + Lv[S] - 1
print('starts', list(s))
cons = [int(A[seq[t],seq[t+1]]) for t in range(n-1)]
print('path cost (consec lags + L)', sum(cons)+L[seq[-1]])
# which predecessor binds each start
bind = []
for t in range(1,n):
    vals = s[:t] + A[S[:t], S[t]]
    b = int(np.argmax(vals)); bind.append(t-b if vals[b] >= s[t] and s[t]>1 else 0)
from collections import Counter
print('binding predecessor distance', sorted(Counter(bind).items()))
import json; json.dump(seq, open('/workspace/Scratch/w%d_seq_%s.json'%(wi+1,sys.argv[2]),'w'))
