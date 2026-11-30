import sys,random,math,time
sys.path.insert(0,'/app')
from txn_simulator import Workload
from workloads import WORKLOAD_1
from dagmodel import build
random.seed(int(sys.argv[2]) if len(sys.argv)>2 else 0)
w=Workload(WORKLOAD_1); L,d=build(w); n=100
D=[[0]*(n+1) for _ in range(n+1)]
for i in range(n):
    for j in range(n):
        if i!=j: D[i][j]=d[i][j]
# tour over n+1 nodes, node n dummy (path ends)
tour=list(range(n+1)); random.shuffle(tour)
def tcost(t): return sum(D[t[k]][t[(k+1)%len(t)]] for k in range(len(t)))
cur=tcost(tour); best=cur; bt=tour[:]
secs=float(sys.argv[1]); t0=time.time(); N=n+1
while time.time()-t0<secs:
    temp=2.0*(0.02/2.0)**((time.time()-t0)/secs)
    # or-opt: move segment [i, i+l) to after position j
    l=random.randint(1,3); i=random.randrange(N)
    seg=[tour[(i+k)%N] for k in range(l)]
    a=tour[(i-1)%N]; b=tour[(i+l)%N]
    rest=[tour[(i+l+k)%N] for k in range(N-l)]  # starts with b, ends with a
    p=random.randrange(len(rest)-1)
    x=rest[p]; y=rest[p+1]
    delta=-D[a][seg[0]]-D[seg[-1]][b]+D[a][b]-D[x][y]+D[x][seg[0]]+D[seg[-1]][y]
    if delta<=0 or random.random()<math.exp(-delta/temp):
        tour=rest[:p+1]+seg+rest[p+1:]
        cur+=delta
        if cur<best: best=cur; bt=tour[:]
k=bt.index(n); path=bt[k+1:]+bt[:k]
print('ATSP path sum',best,'-> 16+path',16+best,'true makespan of this order',w.get_opt_seq_cost(path))
