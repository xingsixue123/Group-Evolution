import sys,random,math,time; sys.path.insert(0,'/workspace/Scratch/r1'); sys.path.insert(0,'/app')
from eng import *; from layer import dpair; from txn_simulator import Workload; import workloads
w=Workload(workloads.WORKLOAD_1); T,L,K=prep(w); D=dpair(T,L); n=100
iters=int(sys.argv[1]); rng=random.Random(int(sys.argv[2]))
# path with sentinels: cost(a,b)=D[a][b]; node n = dummy start/end with 0 cost
N=n+1
C=[[0]*N for _ in range(N)]
for i in range(n):
    for j in range(n): C[i][j]=D[i][j] if i!=j else 0
p=list(range(N)); rng.shuffle(p)  # cyclic tour including dummy
def tour_cost(p): return sum(C[p[k]][p[(k+1)%N]] for k in range(N))
cur=tour_cost(p); best=cur
t0,t1=3.0,0.2
for it in range(iters):
    temp=t0*(t1/t0)**(it/iters)
    # or-opt: move segment [i,i+l) to after position j (cyclic indices handled by rotating)
    l=rng.randint(1,3); i=rng.randrange(N)
    seg=[p[(i+k)%N] for k in range(l)]
    a=p[(i-1)%N]; b=p[(i+l)%N]
    # choose j not in segment and not a
    rest_start=(i+l)%N
    m=rng.randrange(N-l-1)  # position in rest after which to insert (excluding a->b edge as identity)
    x=p[(rest_start+m)%N]; y=p[(rest_start+m+1)%N]
    if x==a: continue
    delta = -C[a][seg[0]] - C[seg[-1]][b] + C[a][b] - C[x][y] + C[x][seg[0]] + C[seg[-1]][y]
    if delta<=0 or rng.random()<math.exp(-delta/temp):
        rest=[p[(rest_start+k)%N] for k in range(N-l)]
        pos=m+1
        p=rest[:pos]+seg+rest[pos:]
        cur+=delta
        if cur<best: best=cur; bp=p[:]
print('best ATSP tour (path sum)',best, 'check',tour_cost(bp))
k=bp.index(n); path=bp[k+1:]+bp[:k]
print('true cost of that path', cost(T,L,K,path))
