import sys, random, importlib.util, json
sys.path.insert(0,'/app')
from txn_simulator import Workload
from workloads import WORKLOAD_1, WORKLOAD_2, WORKLOAD_3
spec=importlib.util.spec_from_file_location('cand', sys.argv[1]); ip=importlib.util.module_from_spec(spec); spec.loader.exec_module(ip)
rng=random.Random(0)
def relabel(w):
    t=list(json.loads(w).values()); rng.shuffle(t)
    keys=sorted({o.split('-')[1] for x in t for o in x.split() if o!='*'}); new=rng.sample(range(1,5000),len(keys)); km=dict(zip(keys,map(str,new)))
    return json.dumps({f"txn{i}":" ".join(o if o=='*' else o.split('-')[0]+'-'+km[o.split('-')[1]] for o in x.split()) for i,x in enumerate(t)})
bad=0
for W_ in (WORKLOAD_1,WORKLOAD_2,WORKLOAD_3):
    for w in (W_, relabel(W_)):
        wl=Workload(w); E=ip._Engine(wl); n=E.n
        for _ in range(60):
            s=rng.sample(range(n),n); k=rng.randint(1,n)
            if E.cost2(s[:k])[0]!=wl.get_opt_seq_cost(s[:k]): bad+=1
        for _ in range(5):
            s=rng.sample(range(n),n); q=rng.randint(1,12); X=s[:q]; P=s[q:q+rng.randint(0,n-q)]
            ms,se=E.probe_multi(P,X)
            for a in range(q):
                for r in range(len(P)+1):
                    if (ms[a,r],se[a,r])!=E.cost2(P[:r]+[X[a]]+P[r:]): bad+=1
print('mismatches',bad)
if hasattr(ip._Engine,'probe_block'):
    bad=0
    for W_ in (WORKLOAD_1,WORKLOAD_2,WORKLOAD_3):
        wl=Workload(W_); E=ip._Engine(wl); n=E.n
        for _ in range(5):
            s=rng.sample(range(n),n); L=rng.randint(1,8); seg=s[:L]; P=s[L:]
            ms,se=E.probe_block(P,seg)
            for r in range(len(P)+1):
                if (ms[r],se[r])!=E.cost2(P[:r]+seg+P[r:]): bad+=1
    print('block mismatches',bad)
