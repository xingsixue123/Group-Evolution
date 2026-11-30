import sys,json; sys.path.insert(0,'/workspace/Scratch/r1'); sys.path.insert(0,'/app')
from layer2 import run
h=int(sys.argv[1]); seed=int(sys.argv[2]); it=int(sys.argv[3])
b,c,s=run('WORKLOAD_3',h,it,seed)
print('h',h,'seed',seed,b,c,flush=True); json.dump(s,open(f'logs/w3_{h}_{seed}_{c}.json','w'))
