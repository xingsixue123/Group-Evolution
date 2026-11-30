import sys, json, random
sys.path.insert(0,'/app')
from txn_simulator import Workload
from workloads import WORKLOAD_1, WORKLOAD_2, WORKLOAD_3
WL={'W1':WORKLOAD_1,'W2':WORKLOAD_2,'W3':WORKLOAD_3}
def edge_w(wl):
    n=wl.num_txns; T=wl.txns
    L=[t[0][3] for t in T]
    W=[[None]*n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            if i==j: continue
            best=None
            for (oi,ki,pi,_) in T[i]:
                for (oj,kj,pj,_) in T[j]:
                    if ki==kj and (oi=='w' or oj=='w'):
                        v=pi-pj+1
                        if best is None or v>best: best=v
            W[i][j]=best
    return L,W
def dag_cost(L,W,seq):
    st={}
    M=0
    for idx,j in enumerate(seq):
        s=1
        for i in seq[:idx]:
            w=W[i][j]
            if w is not None and st[i]+w>s: s=st[i]+w
        st[j]=s; M=max(M,s+L[j]-1)
    return M
if __name__=='__main__':
    for name,J in WL.items():
        wl=Workload(J); L,W=edge_w(wl)
        n=wl.num_txns
        bad=0
        for _ in range(200):
            seq=list(range(n)); random.shuffle(seq)
            a=wl.get_opt_seq_cost(seq); b=dag_cost(L,W,seq)
            if a!=b: bad+=1
        ne=sum(1 for i in range(n) for j in range(i+1,n) if W[i][j] is not None)
        print(name,'mismatch',bad,'conflict pairs',ne,'of',n*(n-1)//2)
