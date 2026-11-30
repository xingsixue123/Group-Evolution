import sys, random, time, cProfile, pstats
sys.path.insert(0,'/app')
from txn_simulator import Workload
from workloads import WORKLOAD_1
import numpy as np
g={'random':random,'Workload':Workload,'__name__':'blk'}
exec(open(sys.argv[1] if len(sys.argv)>1 else 'v2block.py').read(),g)
wl=Workload(WORKLOAD_1); E=g['_Engine'](wl); rng=random.Random(1)
seq=g['_alns'](E,15,rng,0)
print('alns',E.cost2(seq)[0])
cProfile.run("g['_tabu_squeeze'](E,wl,seq,time.time()+25,rng)",'/tmp/prof.out')
pstats.Stats('/tmp/prof.out').sort_stats('tottime').print_stats(8)
