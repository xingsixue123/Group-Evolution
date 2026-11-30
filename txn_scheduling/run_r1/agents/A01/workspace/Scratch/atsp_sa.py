import numpy as np, random, math, sys
sys.path.insert(0,'.')
from fastsim import *
D=np.load('D1.npy'); n=D.shape[0]
# add dummy node n with 0 edges -> cycle
M=np.zeros((n+1,n+1),dtype=np.int64); M[:n,:n]=D; Ml=M.tolist()
rng=random.Random(int(sys.argv[1]) if len(sys.argv)>1 else 0)
tour=list(range(n+1)); rng.shuffle(tour)
def tc(t): return sum(Ml[t[i]][t[(i+1)%len(t)]] for i in range(len(t)))
cur=tc(tour); best=cur; bt=tour[:]
N=n+1; temp=3.0
for it in range(3000000):
    # relocate single node: remove at i, insert between j,j+1
    i=rng.randrange(N); j=rng.randrange(N)
    if j==i or j==(i-1)%N: continue
    a=tour[(i-1)%N]; x=tour[i]; b=tour[(i+1)%N]; c=tour[j]; d=tour[(j+1)%N]
    delta=Ml[a][b]-Ml[a][x]-Ml[x][b] + Ml[c][x]+Ml[x][d]-Ml[c][d]
    if delta<=0 or rng.random()<math.exp(-delta/temp):
        tour.pop(i); jj=tour.index(c); tour.insert(jj+1,x); cur+=delta
        if cur<best: best=cur; bt=tour[:]
    if it%1000==0: temp=max(0.05,temp*0.997)
print('best chain sum',best,'surrogate makespan',16+best)
k=bt.index(n); seq=bt[k+1:]+bt[:k]
wl=Workload(WORKLOAD_1); T,nk=compile_wl(wl)
print('true makespan of that order', cost(T,nk,seq))
