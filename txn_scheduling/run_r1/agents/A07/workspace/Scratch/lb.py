import sys
from dmodel import *
def hungarian(a):
    # min cost assignment, a: n x n list, returns cost, assignment row->col
    n=len(a); INF=float('inf')
    u=[0]*(n+1); v=[0]*(n+1); p=[0]*(n+1); way=[0]*(n+1)
    for i in range(1,n+1):
        p[0]=i; j0=0; minv=[INF]*(n+1); used=[False]*(n+1)
        while True:
            used[j0]=True; i0=p[j0]; delta=INF; j1=0
            for j in range(1,n+1):
                if not used[j]:
                    cur=a[i0-1][j-1]-u[i0]-v[j]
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
    ass=[0]*n
    for j in range(1,n+1): ass[p[j]-1]=j-1
    return sum(a[i][ass[i]] for i in range(n)), ass
def ap_bound(D,L,nodes):
    # min ham path over nodes: value = sum d + L_last; dummy node index m
    m=len(nodes); BIG=10**6
    a=[[BIG]*(m+1) for _ in range(m+1)]
    for i,u in enumerate(nodes):
        for j,v in enumerate(nodes):
            if i!=j and D[u][v]>NEG: a[i][j]=D[u][v]
        a[i][m]=L[u]; a[m][i]=0
    c,ass=hungarian(a)
    # count subtours
    seen=[False]*(m+1); cyc=0
    for i in range(m+1):
        if not seen[i]:
            cyc+=1; j=i
            while not seen[j]: seen[j]=True; j=ass[j]
    return c,cyc
if __name__=='__main__':
    w=Workload(WORKLOAD_1); D,L=dmatrix(w)
    print('W1 AP bound',ap_bound(D,L,list(range(100))))
