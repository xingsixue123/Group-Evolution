import sys
sys.path.insert(0,'/workspace/Scratch')
from fasteval import *
import numpy as np
NOC = None
def delta_matrix(T, n):
    D = np.full((n,n), -10**6, dtype=np.int64)  # -1e6 = no conflict
    for i in range(n):
        Li, oi = T[i]
        mi = {}
        for k,p,w in oi: mi.setdefault(k, []).append((p,w))
        for j in range(n):
            if i==j: continue
            best = None
            for k,p,w in T[j][1]:
                if k in mi:
                    for (pi,wi) in mi[k]:
                        if wi or w:
                            v = pi - p + 1
                            if best is None or v>best: best=v
            if best is not None: D[i,j]=best
    return D
def hungarian(C):
    # min-cost assignment, square C
    n = len(C); INF=float('inf')
    u=[0]*(n+1); v=[0]*(n+1); p=[0]*(n+1); way=[0]*(n+1)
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
    ans = sum(C[p[j]-1][j-1] for j in range(1,n+1))
    return ans
if __name__=='__main__':
    for wi,W in enumerate((WORKLOAD_1,WORKLOAD_2,WORKLOAD_3)):
        wl=Workload(W); T,nk=compile_wl(wl); n=wl.num_txns
        D=delta_matrix(T,n)
        conf = (D>-10**6)
        off = conf.sum()-0
        print('W%d conflicting ordered pairs %d / %d'%(wi+1, off, n*(n-1)))
        vals = D[conf]
        print('  delta min %d max %d mean %.2f'%(vals.min(), vals.max(), vals.mean()))
        rowmin = np.where(conf, D, 10**6).min(axis=1)
        print('  mean row-min delta %.2f'%rowmin.mean())
        if wi==0:
            # ATSP path LB via assignment with dummy node (index n): dummy->i cost 0 (start), i->dummy cost 0
            C = np.zeros((n+1,n+1)); C[:n,:n]=np.where(conf, D, -15)  # nonconflict: s_j>=1>= s_i-(...)  (heuristic, see notes)
            for i in range(n+1): C[i,i]=10**6
            ap = hungarian(C.tolist())
            print('  AP path relaxation sum', ap, '-> LB', 16+ap)
