import sys
sys.path.insert(0, '/workspace/Scratch'); sys.path.insert(0, '/app')
from model import *
from collections import defaultdict
for wi, wj in enumerate(WL):
    w = Workload(wj); n = w.num_txns
    W, lens = pair_weights(w)
    nconf = sum(1 for i in range(n) for j in range(i+1, n) if W[i][j] is not None)
    print(f'== W{wi+1}: maxlen {max(lens)}, conflicting pairs {nconf}/{n*(n-1)//2}')
    # per-key slot bound: writes exclusive slots, reads >=1 slot; heads/tails
    acc = defaultdict(list)
    for t, txn in enumerate(w.txns):
        for (o, k, p, L) in txn: acc[k].append((o, p, L))
    best = []
    for k, lst in acc.items():
        nw = sum(1 for o,_,_ in lst if o == 'w'); nr = len(lst) - nw
        # simple: min head + slots + min tail
        h = min(p for _,p,_ in lst) - 1; tl = min(L - p for _,p,L in lst)
        lb = h + nw + (1 if nr else 0) + tl
        best.append((lb, k, nw, nr))
    best.sort(reverse=True)
    print(' top per-key slot bounds (lb,key,#w,#r):', best[:6])
    # positive-weight stats
    vals = [W[i][j] for i in range(n) for j in range(n) if i!=j and W[i][j] is not None]
    import collections
    print(' weight histogram', sorted(collections.Counter(vals).items()))
