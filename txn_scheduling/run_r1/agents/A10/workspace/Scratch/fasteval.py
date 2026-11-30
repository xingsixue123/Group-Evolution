import sys, random, time
sys.path.insert(0,'/app')
from txn_simulator import Workload
from workloads import WORKLOAD_1, WORKLOAD_2, WORKLOAD_3

def compile_w(w):
    keys={}
    T=[]
    for t in w.txns:
        rd=[];wr=[]
        for (o,k,p,_) in t:
            ki=keys.setdefault(k,len(keys))
            (wr if o=='w' else rd).append((ki,p))
        L=t[0][3]
        # read: start >= W[k]-p+2 ; write: start >= A[k]-p+2 ; then W/A updated with time s+p-1
        T.append((tuple(rd),tuple(wr),L))
    return T,len(keys)

def cost(seq,T,nk):
    W=[-10**9]*nk; A=[-10**9]*nk; M=0
    for j in seq:
        rd,wr,L=T[j]; s=1
        for k,p in rd:
            v=W[k]-p+2
            if v>s: s=v
        for k,p in wr:
            v=A[k]-p+2
            if v>s: s=v
        for k,p in rd:
            t=s+p-1
            if t>A[k]: A[k]=t
        for k,p in wr:
            t=s+p-1
            W[k]=t
            if t>A[k]: A[k]=t
        e=s+L-1
        if e>M: M=e
    return M
if __name__=='__main__':
    for W_ in [WORKLOAD_1,WORKLOAD_2,WORKLOAD_3]:
        w=Workload(W_); T,nk=compile_w(w); bad=0
        seqs=[random.sample(range(100),100) for _ in range(300)]
        for s in seqs:
            if cost(s,T,nk)!=w.get_opt_seq_cost(s): bad+=1
        t0=time.time(); [cost(s,T,nk) for s in seqs]; t1=time.time(); [w.get_opt_seq_cost(s) for s in seqs]; t2=time.time()
        print('bad',bad,'fast %.3fms sim %.3fms'%((t1-t0)/.3,(t2-t1)/.3))
