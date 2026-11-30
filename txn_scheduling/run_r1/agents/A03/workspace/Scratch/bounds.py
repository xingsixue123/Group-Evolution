from model import *
from collections import defaultdict, Counter
import itertools
INF=10**9
def hungarian(a):
    # min cost assignment, a: n x n list
    n=len(a); u=[0]*(n+1); v=[0]*(n+1); p=[0]*(n+1); way=[0]*(n+1)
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
    ans=[0]*n
    for j in range(1,n+1): ans[p[j]-1]=j-1
    return sum(a[i][ans[i]] for i in range(n)), ans
def hampath_dp(nodes,L,W):
    # min over hamiltonian paths of sum w + L_last (start time 1 => makespan 1+sum+L-1)
    m=len(nodes); idx=nodes
    dp=[[INF]*m for _ in range(1<<m)]
    for a in range(m): dp[1<<a][a]=0
    for S in range(1,1<<m):
        for a in range(m):
            c=dp[S][a]
            if c>=INF: continue
            for b in range(m):
                if S>>b&1: continue
                w=W[idx[a]][idx[b]]
                if w is None: continue  # not clique
                nS=S|1<<b
                if c+w<dp[nS][b]: dp[nS][b]=c+w
    full=(1<<m)-1
    return min(dp[full][a]+L[idx[a]] for a in range(m))
if __name__=='__main__':
    for name in ['W1','W2','W3']:
        wl=Workload(WL[name]); L,W=edge_w(wl); n=len(L)
        print('==',name,'max L',max(L))
        writers=defaultdict(list); readers=defaultdict(list)
        for t,ops in enumerate(wl.txns):
            for (o,k,p,_) in ops:
                (writers if o=='w' else readers)[k].append(t)
        best=[]
        for k in writers:
            C=sorted(set(writers[k]))
            if len(C)<=16:
                b=hampath_dp(C,L,W); best.append((b,k,len(C)))
        best.sort(reverse=True); print(' writer-clique hampath bounds (top):',best[:5])
        if name=='W1':
            # ATSP path relaxation: dummy node 
            N=n+1; a=[[INF]*N for _ in range(N)]
            for i in range(n):
                for j in range(n):
                    if i!=j: a[i][j]=W[i][j]
                a[i][n]=L[i]  # end at i: + L_i
                a[n][i]=0
            c,ans=hungarian(a)
            # count cycles
            seen=[False]*N; cyc=0
            for s in range(N):
                if not seen[s]:
                    cyc+=1; x=s
                    while not seen[x]: seen[x]=True; x=ans[x]
            print(' assignment bound',c,'cycles',cyc)
