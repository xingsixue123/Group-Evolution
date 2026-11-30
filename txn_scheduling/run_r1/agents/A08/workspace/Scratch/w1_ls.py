import sys, random, time; sys.path.insert(0,'/workspace/Scratch')
from model import *
w = Workload(WLS[0]); L, lag = build(w); n = w.num_txns
def pathcost(seq):
    return sum(lag[seq[t]][seq[t+1]] for t in range(n-1)) + L[seq[-1]]
def oropt(seq):
    best = pathcost(seq); improved=True
    while improved:
        improved=False
        for seglen in (1,2,3):
            for i in range(n-seglen+1):
                seg = seq[i:i+seglen]; rest = seq[:i]+seq[i+seglen:]
                for j in range(len(rest)+1):
                    if j==i: continue
                    cand = rest[:j]+seg+rest[j:]
                    c = pathcost(cand)
                    if c < best:
                        best=c; seq=cand; improved=True; break
                if improved: break
            if improved: break
    return best, seq
random.seed(1)
res=[]
t0=time.time()
for r in range(6):
    seq=list(range(n)); random.shuffle(seq)
    c, s = oropt(seq)
    m = w.get_opt_seq_cost(s)
    res.append((c,m)); print('path', c, 'true makespan', m, round(time.time()-t0,1), flush=True)
