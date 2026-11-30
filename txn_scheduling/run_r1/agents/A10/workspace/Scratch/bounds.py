import sys
sys.path.insert(0,'/app')
import numpy as np
from txn_simulator import Workload
from workloads import WORKLOAD_1, WORKLOAD_2, WORKLOAD_3
from dagmodel import build

def hungarian(C):
    # min-cost assignment, square matrix C (n x n), returns cost
    n=C.shape[0]; INF=1e18
    u=np.zeros(n+1); v=np.zeros(n+1); p=np.zeros(n+1,dtype=int); way=np.zeros(n+1,dtype=int)
    for i in range(1,n+1):
        p[0]=i; j0=0; minv=np.full(n+1,INF); used=np.zeros(n+1,bool)
        while True:
            used[j0]=True; i0=p[j0]
            cur=C[i0-1,:]-u[i0]-v[1:]
            free=~used[1:]
            upd=free & (cur<minv[1:])
            minv[1:][upd]=cur[upd]; way[1:][upd]=j0
            mv=np.where(free,minv[1:],INF); j1=int(np.argmin(mv))+1; delta=mv[j1-1]
            idx=np.where(used)[0]
            u[p[idx]]+=delta; v[idx]-=delta
            minv[1:][free]-=delta
            j0=j1
            if p[j0]==0: break
        while True:
            j1=way[j0]; p[j0]=p[j1]; j0=j1
            if j0==0: break
    return sum(C[p[j]-1,j-1] for j in range(1,n+1))

w=Workload(WORKLOAD_1); L,d=build(w); n=w.num_txns
# path relaxation: node n = dummy start/end; cost i->j = d, dummy edges 0
C=np.full((n+1,n+1),1e9)
for i in range(n):
    for j in range(n):
        if i!=j: C[i,j]=d[i][j]
    C[i,n]=0; C[n,i]=0
ap=hungarian(C)
print('W1 assignment bound on sum of consecutive d:',ap,'-> M >=',1+ap+15)
sep=[[min(d[i][j],d[j][i]) for j in range(n)] for i in range(n)]
import collections
print('sep distribution',sorted(collections.Counter(sep[i][j] for i in range(n) for j in range(n) if i<j).items()))
