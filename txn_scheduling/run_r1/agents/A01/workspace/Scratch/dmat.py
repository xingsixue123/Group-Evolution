from fastsim import *
import numpy as np
NEG = -10**6
def dmatrix(T):
    n=len(T)
    D=np.full((n,n),NEG,dtype=np.int64)
    for i in range(n):
        for j in range(n):
            if i==j: continue
            best=NEG
            for (wa,ka,pa) in T[i][0]:
                for (wb,kb,pb) in T[j][0]:
                    if ka==kb and (wa or wb):
                        v=pa-pb+1
                        if v>best: best=v
            D[i,j]=best
    return D

def hungarian(C):
    # min-cost assignment, C square numpy float
    n=len(C); INF=float('inf')
    u=[0.0]*(n+1); v=[0.0]*(n+1); p=[0]*(n+1); way=[0]*(n+1)
    for i in range(1,n+1):
        p[0]=i; j0=0; minv=[INF]*(n+1); used=[False]*(n+1)
        while True:
            used[j0]=True; i0=p[j0]; delta=INF; j1=0
            for j in range(1,n+1):
                if not used[j]:
                    cur=C[i0-1][j-1]-u[i0]-v[j]
                    if cur<minv[j]: minv[j]=cur; way[j]=j0
                    if minv[j]<delta: delta=minv[j]; j1=j
            for j in range(n+1):
                if used[j]: u[p[j]]+=delta; v[j]-=delta
                else: minv[j]-=delta
            j0=j1
            if p[j0]==0: break
        while True:
            j1=way[j0]; p[j0]=p[j1]; j0=j1
            if j0==0: break
    ans=[0]*n
    for j in range(1,n+1): ans[p[j]-1]=j-1
    return sum(C[i][ans[i]] for i in range(n)), ans

if __name__=='__main__':
    for name, W_ in [('W1', WORKLOAD_1), ('W2', WORKLOAD_2), ('W3', WORKLOAD_3)]:
        wl=Workload(W_); T,nk=compile_wl(wl); D=dmatrix(T); n=len(T)
        conf=(D>NEG); np.fill_diagonal(conf,False)
        print(name,'conflict frac',conf.sum()/(n*(n-1)))
        Dc=np.where(conf,D,999)
        print(' row min of d (conflicting):',np.bincount(Dc.min(1)+20)[15:40] if True else '')
        vals=D[conf]; print(' d hist', {int(v):int((vals==v).sum()) for v in np.unique(vals)})
