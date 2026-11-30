from model import *
from collections import defaultdict
import heapq,sys
def jackson(jobs):
    # unit jobs (release r>=1 slot index, tail q): minimize max(t+q); greedy largest tail among released
    jobs=sorted(jobs); t=0; i=0; h=[]; best=0
    while i<len(jobs) or h:
        if not h and t<jobs[i][0]: t=jobs[i][0]
        while i<len(jobs) and jobs[i][0]<=t: heapq.heappush(h,-jobs[i][1]); i+=1
        q=-heapq.heappop(h); best=max(best,t+q); t+=1
    return best
name=sys.argv[1]
wl=Workload(WL[name])
acc=defaultdict(lambda:{'r':[],'w':[]})
for t,ops in enumerate(wl.txns):
    for (o,k,p,Ln) in ops: acc[k][o].append((p,Ln-p))
res=[]
for k,d in acc.items():
    jobs=[(p,q) for p,q in d['w']]
    lb=jackson(jobs) if jobs else 0
    res.append((lb,k,len(d['w']),len(d['r'])))
res.sort(reverse=True)
for r in res[:12]: print(r)
