import sys, numpy as np
sys.path.insert(0,'/workspace/Scratch'); sys.path.insert(0,'/app')
from clean import parse
from workloads import WORKLOAD_1, WORKLOAD_2, WORKLOAD_3
NEG=-10**6
def dmat(tx):
    n=len(tx); D=np.full((n,n),NEG,dtype=np.int64)
    for i in range(n):
        Li,oi=tx[i]
        for j in range(n):
            if i==j: continue
            Lj,oj=tx[j]; best=NEG
            for ta,ka,pa in oi:
                for tb,kb,pb in oj:
                    if ka==kb and (ta=='w' or tb=='w'):
                        best=max(best,pa-pb+1)
            D[i,j]=best
    return D
def hungarian(C):
    # min-cost assignment, C square float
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
    ans=sum(C[p[j]-1][j-1] for j in range(1,n+1))
    return ans
if __name__=='__main__':
    for name,W in [('W1',WORKLOAD_1),('W2',WORKLOAD_2),('W3',WORKLOAD_3)]:
        tx=parse(W); D=dmat(tx); n=len(tx)
        conf=(D>NEG); np.fill_diagonal(conf,False)
        print(name,'conflict density',conf.sum()/(n*(n-1)))
        if conf.sum()==n*(n-1):
            vals=D[conf]; print(' d stats min/mean/max',vals.min(),vals.mean(),vals.max(), ' d(i,j)+d(j,i) mean',(D+D.T)[conf].mean()/1)
            # ATSP path LB via assignment with dummy node
            C=np.zeros((n+1,n+1)); C[:n,:n]=D; np.fill_diagonal(C,1e9); C[n,n]=1e9
            a=hungarian(C.tolist()); L=tx[0][0]
            print(' assignment LB on path sum:',a,' => makespan >=',a+L)
