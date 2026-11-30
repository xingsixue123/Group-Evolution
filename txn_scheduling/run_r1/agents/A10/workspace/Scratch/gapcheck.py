import sys,random,math,time
sys.path.insert(0,'/app')
from quicksa import *
from dagmodel import build
import quicksa
random.seed(5)
w=Workload(WORKLOAD_1); T,nk=compile_w(w); L,d=build(w); n=100
# reuse SA but return seq
def run(secs):
    seq=list(range(n)); random.shuffle(seq)
    f=lambda s:(lambda M,S:(M+S/(n*200.0),M))(*cost2(s,T,nk))
    cur,curM=f(seq); bestM=curM; best=seq[:]; t0=time.time()
    while time.time()-t0<secs:
        temp=3*(0.05/3)**((time.time()-t0)/secs); new=seq[:]
        i=random.randrange(n); x=new.pop(i); new.insert(random.randrange(n),x)
        v,M=f(new)
        if v<=cur or random.random()<math.exp((cur-v)/temp):
            seq,cur=new,v
            if M<bestM: bestM=M; best=new[:]
    return bestM,best
M,seq=run(40)
s={}
for idx,j in enumerate(seq):
    st=1
    for i in seq[:idx]: st=max(st,s[i]+d[i][j])
    s[j]=st
cons=sum(d[a][b] for a,b in zip(seq,seq[1:]))
gaps=[s[b]-s[a] for a,b in zip(seq,seq[1:])]
import collections
print('M',M,'16+sum consecutive d',16+cons,'realized s_last+15',s[seq[-1]]+15)
print('gap dist',sorted(collections.Counter(gaps).items()))
print('consecutive d dist',sorted(collections.Counter(d[a][b] for a,b in zip(seq,seq[1:])).items()))
print('binding non-consecutive count',sum(1 for a,b in zip(seq,seq[1:]) if s[b]-s[a]>max(d[a][b],0)))
