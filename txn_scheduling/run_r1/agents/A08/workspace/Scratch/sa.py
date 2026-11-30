import sys, random, time, math, json; sys.path.insert(0,'/workspace/Scratch')
from model import *; from fast import *
wi = int(sys.argv[1]); seed=int(sys.argv[2]); T = float(sys.argv[3]); random.seed(seed)
w = Workload(WLS[wi]); L, lag = build(w); n = w.num_txns
A, Lv = lagmat(L, lag)
seq = json.load(open(sys.argv[4])) if len(sys.argv)>4 else random.sample(range(n), n)
def ev(q):
    s = starts(q, A); e = s + Lv[np.asarray(q)] - 1
    return int(e.max()) * 1000 + int((e >= e.max()-2).sum())  # tie-break on near-critical count
c = ev(seq); best=(c, seq[:]); t0=time.time(); it=0
temp0 = 1500.0
while time.time()-t0 < T:
    it+=1
    frac = (time.time()-t0)/T; temp = temp0*(1-frac)+20
    q = seq[:]
    r = random.random()
    if r < 0.6:
        i = random.randrange(n); x = q.pop(i); q.insert(random.randrange(n), x)
    elif r < 0.85:
        i, j = random.randrange(n), random.randrange(n); q[i], q[j] = q[j], q[i]
    else:
        i = random.randrange(n-3); k = random.randint(2,6); seg=q[i:i+k]; del q[i:i+k]; q[random.randrange(len(q)+1):0]=seg
    cq = ev(q)
    if cq <= c or random.random() < math.exp((c-cq)/temp):
        seq, c = q, cq
        if c < best[0]: best=(c, seq[:])
print('W%d seed %d best %d true %d iters %d' % (wi+1, seed, best[0]//1000, w.get_opt_seq_cost(best[1]), it), flush=True)
json.dump(best[1], open('/workspace/Scratch/sa_w%d_%d.json'%(wi+1,seed),'w'))
