import sys; sys.path.insert(0,'/workspace/Scratch')
from model import *
from hungarian import hungarian
import numpy as np
w = Workload(WLS[0]); L, lag = build(w); n = w.num_txns
BIG = 10**6
C = np.full((n+1,n+1), BIG, dtype=float)
for i in range(n):
    for j in range(n):
        if i!=j: C[i,j] = lag[i][j]
    C[n,i] = 0; C[i,n] = L[i]
cost, a = hungarian(C)
# count subtours
seen=set(); cyc=0
for s in range(n+1):
    if s in seen: continue
    cyc+=1; x=s
    while x not in seen: seen.add(x); x=a[x]
print('assignment LB', cost, 'cycles', cyc)
