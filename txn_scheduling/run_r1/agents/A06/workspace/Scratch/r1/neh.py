import sys,random,time,math; sys.path.insert(0,'/workspace/Scratch/r1'); sys.path.insert(0,'/app')
from eng import *; from w3 import ends; from txn_simulator import Workload; import workloads
def neh(T,L,K,order,rng,tb=1):
    seq=[]
    for x in order:
        best=None; bp=[]
        for pos in range(len(seq)+1):
            q=seq[:pos]+[x]+seq[pos:]
            E=ends(T,L,K,q); key=(max(E), sum(E) if tb else 0)
            if best is None or key<best: best=key; bp=[pos]
            elif key==best: bp.append(pos)
        pos=rng.choice(bp); seq.insert(pos,x)
    return seq
if __name__=='__main__':
    name=sys.argv[1]; w=Workload(getattr(workloads,name)); T,L,K=prep(w)
    for seed in range(6):
        rng=random.Random(seed); o=list(range(100)); rng.shuffle(o)
        for tb in (0,1):
            s=neh(T,L,K,o,rng,tb); print(name,seed,'tb',tb,w.get_opt_seq_cost(s))
