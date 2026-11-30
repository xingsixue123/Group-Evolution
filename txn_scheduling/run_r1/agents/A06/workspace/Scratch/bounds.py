import sys, json, collections
sys.path.insert(0,'/app')
from workloads import WORKLOAD_1, WORKLOAD_2, WORKLOAD_3
for name, W in [('W1',WORKLOAD_1),('W2',WORKLOAD_2),('W3',WORKLOAD_3)]:
    txns=[t.split() for t in json.loads(W).values()]
    L=max(len(t) for t in txns)
    ops=collections.defaultdict(list)  # key -> list of (type, head, tail, txn)
    for i,t in enumerate(txns):
        for p,o in enumerate(t):
            if o=='*': continue
            ty,k=o.split('-')
            ops[k].append((ty,p,len(t)-1-p,i))
    best=(0,None)
    for k,lst in ops.items():
        ws=[x for x in lst if x[0]=='w']
        rs=[x for x in lst if x[0]=='r']
        # Jackson-type bound on write ops: max over head threshold h and tail threshold q of h + count(head>=h, tail>=q) + q
        hs=sorted(set(x[1] for x in ws)); qs=sorted(set(x[2] for x in ws))
        b=0
        for h in hs:
            for q in qs:
                c=sum(1 for x in ws if x[1]>=h and x[2]>=q)
                if c: b=max(b,h+c+q)
        # plus one read slot if reads exist: crude: h+c+1+q where reads also satisfy head>=h,tail>=q
        b2=0
        for h in hs:
            for q in qs:
                c=sum(1 for x in ws if x[1]>=h and x[2]>=q)
                r=any(x[1]>=h and x[2]>=q for x in rs)
                if c: b2=max(b2,h+c+q+(1 if r else 0))
        if b2>best[0]: best=(b2,k)
    print(name,'L',L,'keys',len(ops),'per-key LB',best, 'nw/nr of that key', sum(1 for x in ops[best[1]] if x[0]=='w'), sum(1 for x in ops[best[1]] if x[0]=='r'))
    top=sorted(ops.items(), key=lambda kv:-sum(1 for x in kv[1] if x[0]=='w'))[:25]
    print('  top keys (key:nw/nr):', ' '.join(f"{k}:{sum(1 for x in v if x[0]=='w')}/{sum(1 for x in v if x[0]=='r')}" for k,v in top))
