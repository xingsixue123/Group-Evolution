from fastsim import *
from collections import Counter
import json
wl = json.loads(WORKLOAD_2)
sh=Counter(); lo=Counter(); lod=Counter(); shd=Counter()
for t in wl.values():
    ops=t.split()
    if len(ops)==21:
        lo[ops[0]]+=1; lod[ops[1]]+=1
    else:
        sh[ops[0]]+=1; shd[ops[2]]+=1
    
print('short per W', sh); print('long per W', lo)
print('long per D', sorted(lod.values(),reverse=True)[:8]); print('short per D', sorted(shd.values(),reverse=True)[:8])
print(list(wl.values())[:2], list(wl.values())[-2:])
