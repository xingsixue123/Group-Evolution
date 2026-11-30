import sys, json, collections
sys.path.insert(0,'/app')
from workloads import WORKLOAD_1, WORKLOAD_2, WORKLOAD_3
for name, W in [('W1',WORKLOAD_1),('W2',WORKLOAD_2),('W3',WORKLOAD_3)]:
    txns = list(json.loads(W).values())
    ops = [t.split() for t in txns]
    lens = collections.Counter(len(o) for o in ops)
    kc = collections.defaultdict(lambda: [0,0,[],[]])
    for o in ops:
        L=len(o)
        for p,op in enumerate(o,1):
            if op=='*': continue
            t,k = op.split('-')
            e=kc[k]
            if t=='w': e[0]+=1
            else: e[1]+=1
            e[2].append(p); e[3].append(L-p)
    print(name, 'lens',dict(lens),'keys',len(kc))
    top = sorted(kc.items(), key=lambda x:-(x[1][0]+x[1][1]))[:16]
    for k,(w,r,ps,ts) in top:
        # simple bound: slots = w + (1 if r else 0); LB = min head + slots-1 + min tail (approx)
        slots = w + (1 if r else 0)
        print(f'  key {k}: W={w} R={r} slots={slots} minpos={min(ps)} maxpos={max(ps)} mintail={min(ts)} LB~{min(ps)+slots-1+min(ts)}')
