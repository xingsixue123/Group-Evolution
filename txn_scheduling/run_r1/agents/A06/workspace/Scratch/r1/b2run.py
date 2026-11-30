import sys, random, time, json
sys.path.insert(0,'/workspace/Scratch/r1'); sys.path.insert(0,'/app')
from blk2 import *; import workloads; from txn_simulator import Workload
name=sys.argv[1]; secs=float(sys.argv[2]); seed=int(sys.argv[3]); lmax=int(sys.argv[4]); t0=float(sys.argv[5]); t1=float(sys.argv[6]); ml=float(sys.argv[7])
w=Workload(getattr(workloads,name)); T,L,K=prep(w); n=len(T); D=dmatrix(T,n); rng=random.Random(seed)
init=list(range(n)); rng.shuffle(init); st={}
b,s=search(T,L,K,D,init,time.time()+secs,rng,temp0=t0,temp1=t1,lmax=lmax,mean_l=ml,stats=st)
print(name,'lmax',lmax,'t0',t0,'t1',t1,'ml',ml,'seed',seed,'best',b,'check',w.get_opt_seq_cost(s),'iters',st['it'],flush=True)
json.dump(s,open(f'logs/b2r_{name}_{seed}_{b}.json','w'))
