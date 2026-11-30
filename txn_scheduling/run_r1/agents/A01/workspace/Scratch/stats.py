from fastsim import *
from collections import Counter, defaultdict
for name, W_ in [('W1', WORKLOAD_1), ('W2', WORKLOAD_2), ('W3', WORKLOAD_3)]:
    wl = Workload(W_)
    T, nk = compile_wl(wl)
    lens = Counter(L for _, L in T)
    print(name, 'lens', lens, 'nkeys', nk)
    wc = Counter(); rc = Counter(); minp=defaultdict(lambda:99); mint=defaultdict(lambda:99)
    txnsk = defaultdict(set)
    for i,(ops,L) in enumerate(T):
        for w,k,p in ops:
            (wc if w else rc)[k]+=1
            minp[k]=min(minp[k],p); mint[k]=min(mint[k],L-p); txnsk[k].add(i)
    rows=[]
    for k in range(nk):
        steps = wc[k] + (1 if rc[k] else 0)
        lb = minp[k] + steps - 1 + mint[k]
        rows.append((lb,k,wc[k],rc[k],len(txnsk[k])))
    rows.sort(reverse=True)
    print(' top keys (naive LB, key, writes, reads, ntxn):', rows[:12])
    print(' maxlen LB', max(L for _,L in T))
