import sys, random, importlib.util, json, itertools
sys.path.insert(0,'/app')
from txn_simulator import Workload
spec=importlib.util.spec_from_file_location('cand', sys.argv[1]); ip=importlib.util.module_from_spec(spec); spec.loader.exec_module(ip)
rng=random.Random(5); tight=0; tot=0
for trial in range(400):
    n=rng.randint(2,6); d={}
    for i in range(n):
        L=rng.randint(1,6)
        ops=[rng.choice(['*',f"r-{rng.randint(1,3)}",f"w-{rng.randint(1,3)}"]) for _ in range(L)]
        if all(o=='*' for o in ops): ops[0]='w-1'
        d[f"txn{i}"]=" ".join(ops)
    wl=Workload(json.dumps(d)); E=ip._Engine(wl)
    opt=min(E.cost2(list(p))[0] for p in itertools.permutations(range(n)))
    lb=E.lower_bound(); tot+=1; tight+=(lb==opt)
    assert lb<=opt,(d,lb,opt)
print('LB valid on',tot,'tight',tight)
