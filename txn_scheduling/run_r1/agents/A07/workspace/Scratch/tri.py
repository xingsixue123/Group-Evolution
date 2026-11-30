from dmodel import *
w=Workload(WORKLOAD_1); D,L=dmatrix(w); n=100
viol=0;tot=0;mx=0
import random
for _ in range(200000):
    a,b,c=random.sample(range(n),3)
    tot+=1
    x=D[a][c]-(D[a][b]+D[b][c])
    if x>0: viol+=1; mx=max(mx,x)
print('triangle violations frac',viol/tot,'max excess',mx)
import collections
print(collections.Counter(D[u][v] for u in range(n) for v in range(n) if u!=v).most_common())
