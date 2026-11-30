import sys, random, importlib.util, json
sys.path.insert(0,'/app')
from txn_simulator import Workload
spec=importlib.util.spec_from_file_location('cand', sys.argv[1]); ip=importlib.util.module_from_spec(spec); spec.loader.exec_module(ip)
rng=random.Random(3)
for n in (1,2,3,4,5,7,12):
    for trial in range(3):
        d={}
        for i in range(n):
            L=rng.randint(1,6)
            d[f"txn{i}"]=" ".join(rng.choice(['*',f"r-{rng.randint(1,4)}",f"w-{rng.randint(1,4)}"]) for _ in range(L))
        wl=Workload(json.dumps(d)); E=ip._Engine(wl)
        if any(len(t)==0 for t in wl.txns): continue   # simulator itself cannot cost all-'*' txns
        seq=ip._alns(E, 0.3, rng, E.lower_bound())
        assert sorted(seq)==list(range(n)), (n, seq)
        c=wl.get_opt_seq_cost(seq)
        assert c>=E.lower_bound(), (c, E.lower_bound(), d)
print('small ok')
