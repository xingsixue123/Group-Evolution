import sys, random
sys.path.insert(0,'/app')
from workloads import WORKLOAD_1, WORKLOAD_2, WORKLOAD_3
from txn_simulator import Workload
NEG=-10**9
def dmatrix(w):
    n=w.num_txns; D=[[NEG]*n for _ in range(n)]
    L=[t[0][3] if t else 0 for t in w.txns]
    for u in range(n):
        for v in range(n):
            if u==v: continue
            best=NEG
            for o1,k1,q,_ in w.txns[u]:
                for o2,k2,p,_ in w.txns[v]:
                    if k1==k2 and (o1=='w' or o2=='w'):
                        best=max(best,q-p+1)
            D[u][v]=best
    return D,L
def cost(D,L,seq):
    s={};M=0
    for i,t in enumerate(seq):
        st=1
        for u in seq[:i]:
            if D[u][t]>NEG: st=max(st,s[u]+D[u][t])
        s[t]=st; M=max(M,st+L[t]-1)
    return M
if __name__=='__main__':
    for W in (WORKLOAD_1,WORKLOAD_2,WORKLOAD_3):
        w=Workload(W); D,L=dmatrix(w); bad=0
        for _ in range(300):
            seq=list(range(w.num_txns)); random.shuffle(seq)
            k=random.randint(1,100); seq=seq[:k]
            if cost(D,L,seq)!=w.get_opt_seq_cost(seq): bad+=1
        print('mismatches',bad)
