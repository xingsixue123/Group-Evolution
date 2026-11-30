import sys; sys.path.insert(0,'/workspace/Scratch')
from model import *
from collections import Counter, defaultdict
for wi, W in enumerate(WLS):
    w = Workload(W); L, lag = build(w); n = w.num_txns
    print('=== W%d'%(wi+1), 'n', n, 'L', Counter(L))
    kw = Counter(); kr = Counter(); dup=0
    wpos = defaultdict(list); rpos=defaultdict(list)
    for t in w.txns:
        ks=[k for (_,k,_,_) in t]
        if len(ks)!=len(set(ks)): dup+=1
        for (o,k,p,_) in t:
            (kw if o=='w' else kr)[k]+=1
            (wpos if o=='w' else rpos)[k].append(p)
    print('txns with dup keys', dup, 'nkeys', len(set(kw)|set(kr)))
    top = sorted(set(kw)|set(kr), key=lambda k:-(kw[k]+kr[k]))[:12]
    for k in top:
        print('  key',k,'w',kw[k],'r',kr[k], 'wpos', sorted(Counter(wpos[k]).items())[:20])
    conf = sum(1 for i in range(n) for j in range(i+1,n) if lag[i][j] is not None)
    print('conflicting pairs', conf, 'of', n*(n-1)//2)
    pm = Counter(min(lag[i][j],lag[j][i]) for i in range(n) for j in range(i+1,n) if lag[i][j] is not None)
    print('min pair lag dist', sorted(pm.items()))
