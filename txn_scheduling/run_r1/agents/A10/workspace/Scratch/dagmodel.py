import sys, random, json
sys.path.insert(0,'/app')
from txn_simulator import Workload
from workloads import WORKLOAD_1, WORKLOAD_2, WORKLOAD_3

def build(w):
    n=w.num_txns
    L=[w.txns[i][0][3] if w.txns[i] else 0 for i in range(n)]
    # d[i][j]: min start offset of j after i if i precedes j (None if no conflict)
    d=[[None]*n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            if i==j: continue
            best=None
            for (ti,ki,pi,_) in w.txns[i]:
                for (tj,kj,pj,_) in w.txns[j]:
                    if ki==kj and (ti=='w' or tj=='w'):
                        v=pi-pj+1
                        if best is None or v>best: best=v
            d[i][j]=best
    return L,d

def dagcost(seq,L,d):
    s={}
    M=0
    for idx,j in enumerate(seq):
        st=1
        for i in seq[:idx]:
            if d[i][j] is not None: st=max(st,s[i]+d[i][j])
        s[j]=st; M=max(M,st+L[j]-1)
    return M

if __name__=='__main__':
    for name,W in [('W1',WORKLOAD_1),('W2',WORKLOAD_2),('W3',WORKLOAD_3)]:
        w=Workload(W); L,d=build(w)
        bad=0
        for t in range(300):
            seq=list(range(w.num_txns)); random.shuffle(seq)
            a=w.get_opt_seq_cost(seq); b=dagcost(seq,L,d)
            if a!=b: bad+=1
        print(name,'mismatches',bad)
