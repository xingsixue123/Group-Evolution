import sys, random, math, time
sys.path.insert(0,'/workspace/Scratch'); sys.path.insert(0,'/app')
from clean import parse, clean_cost
import workloads
W=getattr(workloads,sys.argv[1]); T=float(sys.argv[2]); seed=int(sys.argv[3])
random.seed(seed)
tx=parse(W); n=len(tx)
p=list(range(n)); random.shuffle(p)
c=clean_cost(tx,p); best=c; bp=p[:]
t0=time.time(); it=0; temp0=2.0
while time.time()-t0<T:
    it+=1
    frac=(time.time()-t0)/T; temp=temp0*(1-frac)+0.05
    q=p[:]
    if random.random()<0.7:
        i=random.randrange(n); x=q.pop(i); q.insert(random.randrange(n),x)
    else:
        i,j=random.randrange(n),random.randrange(n); q[i],q[j]=q[j],q[i]
    cq=clean_cost(tx,q)
    if cq<=c or random.random()<math.exp((c-cq)/temp):
        p=q;c=cq
        if c<best: best=c;bp=p[:]
print(sys.argv[1],'best',best,'iters',it)
