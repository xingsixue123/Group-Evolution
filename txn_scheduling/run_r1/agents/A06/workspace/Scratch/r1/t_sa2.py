import sys,random,time,json; sys.path.insert(0,'/workspace/Scratch/r1'); sys.path.insert(0,'/app')
from eng import *; from txn_simulator import Workload; import workloads
name=sys.argv[1]; iters=int(sys.argv[2]); seed=int(sys.argv[3]); t0=float(sys.argv[4]); t1=float(sys.argv[5])
w=Workload(getattr(workloads,name)); T,L,K=prep(w); rng=random.Random(seed)
init=list(range(100)); rng.shuffle(init)
if len(sys.argv)>6: init=json.load(open(sys.argv[6]))
t=time.time(); b,s=sa(T,L,K,init,iters,t0,t1,rng)
print(name,seed,t0,t1,'best',b,'check',w.get_opt_seq_cost(s),'%.1fs'%(time.time()-t))
json.dump(s,open(f'/workspace/Scratch/r1/logs/sa_{name}_{seed}_{b}.json','w'))
