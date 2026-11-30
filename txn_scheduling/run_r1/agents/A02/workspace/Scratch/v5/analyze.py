import sys, random, time, pickle
sys.path.insert(0,'/app')
from txn_simulator import Workload
from workloads import WORKLOAD_1
import numpy as np
g={'random':random,'Workload':Workload,'__name__':'blk'}
exec(open('v5block.py').read(),g)
wl=Workload(WORKLOAD_1)
try:
    seq=pickle.load(open('/workspace/Scratch/w1best.pkl','rb'))
except Exception:
    g['_SEC_PER_OP']=float(sys.argv[1])/sum(len(t) for t in wl.txns); g['_T_START']=time.time(); g['_TABU_SHARE']=0.0
    m,seq=g['get_best_schedule'](wl,10); pickle.dump(seq,open('/workspace/Scratch/w1best.pkl','wb'))
D,L,lb=g['_delay_matrix'](wl)
h=g['_heads'](D,seq); s={t:int(h[i]) for i,t in enumerate(seq)}
M=wl.get_opt_seq_cost(seq); print('makespan',M)
for key in ['1','2','3','4','5','6','7','8','9','10']:
    tl={}
    for i,txn in enumerate(wl.txns):
        for (o,k,p,_) in txn:
            if k==key: tl.setdefault(s[i]+p-1,[]).append(o)
    times=sorted(tl); lo,hi=times[0],times[-1]
    line=''.join(('W' if 'w' in tl[t] else 'r') if t in tl else '.' for t in range(1,M+1))
    nw=sum(1 for t in times if 'w' in tl[t]); nr=sum(1 for t in times if 'w' not in tl[t])
    print('%3s W%2d rslots%2d busy%3d idle-in-span%3d '%(key,nw,nr,nw+nr,hi-lo+1-nw-nr), line)
