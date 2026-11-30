import sys,random,time; sys.path.insert(0,'.')
exec(open('w3layer.py').read().split('best=99')[0])
rng=random.Random(5); res=[]
t0=time.time()
for rest in range(100):
    rank=list(range(nk)); rng.shuffle(rank)
    c=cost(build(rank),T,nk)
    for it in range(400):
        i,j=rng.randrange(nk),rng.randrange(nk); r2=rank[:]; r2[i],r2[j]=r2[j],r2[i]
        c2=cost(build(r2),T,nk)
        if c2<=c: rank,c=r2,c2
    res.append(c)
import collections; print(collections.Counter(res), time.time()-t0)
