import sys, random, importlib.util, json
sys.path.insert(0,'/app')
from txn_simulator import Workload
from workloads import WORKLOAD_1, WORKLOAD_2, WORKLOAD_3
import numpy as np
spec=importlib.util.spec_from_file_location('cand', sys.argv[1]); ip=importlib.util.module_from_spec(spec); spec.loader.exec_module(ip)
rng=random.Random(0)
def relabel(w):
    t=list(json.loads(w).values()); rng.shuffle(t)
    keys=sorted({o.split('-')[1] for x in t for o in x.split() if o!='*'}); new=rng.sample(range(1,5000),len(keys)); km=dict(zip(keys,map(str,new)))
    return json.dumps({f"txn{i}":" ".join(o if o=='*' else o.split('-')[0]+'-'+km[o.split('-')[1]] for o in x.split()) for i,x in enumerate(t)})
def synth(n):
    d={}
    for i in range(n):
        L=rng.randint(1,8); ops=[rng.choice(['*',f"r-{rng.randint(1,4)}",f"w-{rng.randint(1,4)}"]) for _ in range(L)]
        if all(o=='*' for o in ops): ops[0]='r-1'
        d[f"txn{i}"]=" ".join(ops)
    return json.dumps(d)
bad=0; cnt=0
ws=[]
for W_ in (WORKLOAD_1,WORKLOAD_2,WORKLOAD_3): ws+= [W_, relabel(W_)]
ws+=[synth(rng.randint(2,30)) for _ in range(20)]
for w in ws:
    wl=Workload(w); E=ip._Engine(wl); n=E.n
    for _ in range(30):
        s=rng.sample(range(n),n); k=rng.randint(1,n)
        ref=wl.get_opt_seq_cost(s[:k]); cnt+=1
        if E.cost2(s[:k])[0]!=ref or E.heads(np.array(s[:k]))[1]!=ref or E.heads_tails(np.array(s[:k]))[2]!=ref: bad+=1
    for _ in range(4):
        s=rng.sample(range(n),n); q=rng.randint(1,min(8,n)); X=s[:q]; P=s[q:q+rng.randint(0,n-q)]
        o=np.array(P,dtype=np.int64); hs,tl,ms=E.heads_tails(o)
        c,th=E.probe(o,hs,tl,ms,X)
        for a in range(q):
            for r in range(len(P)+1):
                cnt+=1
                if c[a,r]!=wl.get_opt_seq_cost(P[:r]+[X[a]]+P[r:]): bad+=1
        c,th=E.probe_block(o,hs,tl,ms,X)
        for r in range(len(P)+1):
            cnt+=1
            if c[r]!=wl.get_opt_seq_cost(P[:r]+X+P[r:]): bad+=1
print('checks',cnt,'mismatches',bad)
if hasattr(ip._Engine,'best_window'):
    import itertools
    bad=0
    for w in [WORKLOAD_1,WORKLOAD_3]+[synth(rng.randint(8,20)) for _ in range(5)]:
        wl=Workload(w); E=ip._Engine(wl); n=E.n
        for _ in range(3):
            s=rng.sample(range(n),n); ww=rng.randint(2,6); a=rng.randrange(n-ww+1)
            got=E.best_window(s,a,ww,rng)
            best=min(wl.get_opt_seq_cost(s[:a]+list(p)+s[a+ww:]) for p in itertools.permutations(s[a:a+ww]))
            if wl.get_opt_seq_cost(s[:a]+got+s[a+ww:])!=best or sorted(got)!=sorted(s[a:a+ww]): bad+=1
    print('window mismatches',bad)
if hasattr(ip._Engine,'heads_tails_after_insert'):
    bad=0
    for w in [WORKLOAD_1,WORKLOAD_2,WORKLOAD_3]+[synth(rng.randint(2,20)) for _ in range(10)]:
        wl=Workload(w); E=ip._Engine(wl); n=E.n
        for _ in range(20):
            s=rng.sample(range(n),n); P=s[1:rng.randint(1,n)]; x=s[0]; r=rng.randint(0,len(P))
            a=E.heads_tails(np.array(P,dtype=np.int64)); o=np.array(P[:r]+[x]+P[r:],dtype=np.int64)
            b=E.heads_tails_after_insert(o,a[0],a[1],r); c=E.heads_tails(o)
            if not ((b[0]==c[0]).all() and (b[1]==c[1]).all() and b[2]==c[2]): bad+=1
    print('incremental mismatches',bad)
