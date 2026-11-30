import sys, json, random
sys.path.insert(0,'/app')
from workloads import WORKLOAD_1, WORKLOAD_2, WORKLOAD_3
from txn_simulator import Workload
def parse(W):
    out=[]
    for t in json.loads(W).values():
        ops=t.split(); L=len(ops)
        out.append((L,[(o[0],o[2:],p) for p,o in enumerate(ops) if o!='*']))
    return out
def clean_cost(tx, seq):
    lastw={}; lasta={}; M=0
    for i in seq:
        L,ops=tx[i]
        s=0
        for ty,k,p in ops:
            if ty=='w': b=lasta.get(k,-1)+1
            else: b=lastw.get(k,-1)+1
            s=max(s,b-p)
        for ty,k,p in ops:
            t=s+p
            lasta[k]=max(lasta.get(k,-1),t)
            if ty=='w': lastw[k]=max(lastw.get(k,-1),t)
        M=max(M,s+L)
    return M
if __name__=='__main__':
    for W in (WORKLOAD_1,WORKLOAD_2,WORKLOAD_3):
        wl=Workload(W); tx=parse(W); bad=0
        for trial in range(300):
            seq=list(range(100)); random.shuffle(seq)
            n=random.randint(1,100); seq=seq[:n] if trial%3==0 else seq
            a=wl.get_opt_seq_cost(seq); b=clean_cost(tx,seq)
            if a!=b: bad+=1
        print('mismatch',bad)
