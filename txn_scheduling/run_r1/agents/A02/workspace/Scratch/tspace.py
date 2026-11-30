# time-space tabu search at fixed span (prototype)
import sys, random, time
import numpy as np
sys.path.insert(0,'/workspace/Scratch')
from fasteval import *
from delta import delta_matrix

def starts(T, nk, seq):
    NEG=-10**9; lw=[NEG]*nk; mx=[NEG]*nk; S=[0]*len(T)
    for i in seq:
        L,ops=T[i]; s=1
        for k,p,w in ops:
            if w:
                if mx[k]!=NEG and mx[k]+1-p>s: s=mx[k]+1-p
            elif lw[k]!=NEG and lw[k]+1-p>s: s=lw[k]+1-p
        for k,p,w in ops:
            t=s+p
            if w: lw[k]=t
            if t>mx[k]: mx[k]=t
        S[i]=s
    return S

class TS:
    def __init__(self, D, conf, L, M, s0, rnd):
        self.n=n=len(L); self.D=D; self.conf=conf; self.L=np.array(L)
        self.set_M(M, s0); self.rnd=rnd
    def set_M(self, M, s0):
        n=self.n; self.M=M
        self.smax = M - self.L + 1          # s_i in [1, smax_i]
        V = int(self.smax.max())
        self.V=V
        self.vals = np.arange(1, V+1)
        self.s = np.minimum(np.array(s0), self.smax)
        self.recompute()
    def viol_rows(self, j, sj):
        # for all i: violation count contribution of pair (i,j) if s_i = v, for all v  -> (n, V) bool
        # i->j ok iff v <= sj - D[i,j]; j->i ok iff v >= sj + D[j,i]
        lo = sj - self.D[:, j]   # v <= lo ok
        hi = sj + self.D[j, :]   # v >= hi ok
        v = self.vals[None, :]
        bad = (v > lo[:, None]) & (v < hi[:, None]) & self.conf[:, j][:, None]
        return bad
    def recompute(self):
        n=self.n
        P = np.zeros((n, self.V), dtype=np.int32)
        for j in range(n):
            P += self.viol_rows(j, self.s[j])
        # forbid values beyond smax
        self.P = P
        self.big = (self.vals[None,:] > self.smax[:,None]) * 10**6
    def cur(self):
        return self.P[np.arange(self.n), self.s-1]
    def total(self):
        return int(self.cur().sum())//2
    def move(self, i, v):
        old = self.s[i]
        self.P -= self.viol_rows(i, old)
        self.s[i] = v
        self.P += self.viol_rows(i, v)
    def run(self, maxit, t_end):
        n=self.n; rnd=self.rnd
        tabu = np.zeros((n, self.V), dtype=np.int64)
        f = self.total(); best=f; it=0
        while f>0 and it<maxit and time.time()<t_end:
            it+=1
            c = self.cur()
            confl = np.nonzero(c>0)[0]
            sub = self.P[confl] + self.big[confl] - c[confl][:,None]
            istabu = tabu[confl] > it
            cand = np.where(istabu & (f + sub >= best), 10**7, sub)
            # forbid staying
            cand[np.arange(len(confl)), self.s[confl]-1] = 10**7
            m = cand.min()
            idx = np.argwhere(cand==m)
            a,b = idx[rnd.randrange(len(idx))]
            i = confl[a]; v = b+1
            tabu[i, self.s[i]-1] = it + 10 + rnd.randrange(10) + int(0.6*len(confl))
            self.move(i, v)
            f += int(m)
            if f<best: best=f
        return f, it

def order_from_starts(s, D, conf):
    n=len(s)
    # edge a->b if a must precede b: b's start satisfies a->b and not b->a, or (both ok) and s order
    import heapq
    s=list(map(int,s)); indeg=[0]*n; succ=[[] for _ in range(n)]
    for a in range(n):
        for b in range(a+1,n):
            if not conf[a,b]: continue
            ab = s[b]-s[a] >= D[a,b]; ba = s[a]-s[b] >= D[b,a]
            if ab and ba: e = (a,b) if (s[a],a)<(s[b],b) else (b,a)
            elif ab: e=(a,b)
            elif ba: e=(b,a)
            else: e = (a,b) if (s[a],a)<(s[b],b) else (b,a)
            succ[e[0]].append(e[1]); indeg[e[1]]+=1
    h=[(s[i],i) for i in range(n) if indeg[i]==0]; heapq.heapify(h); out=[]
    while h:
        _,i=heapq.heappop(h); out.append(i)
        for j in succ[i]:
            indeg[j]-=1
            if indeg[j]==0: heapq.heappush(h,(s[j],j))
    if len(out)<n:  # cycle: fall back to sort
        rest=sorted((i for i in range(n) if i not in set(out)), key=lambda i:s[i]); out+=rest
    return out

if __name__=='__main__':
    wi=int(sys.argv[1]); secs=float(sys.argv[2])
    wl=Workload([WORKLOAD_1,WORKLOAD_2,WORKLOAD_3][wi]); T,nk=compile_wl(wl); n=wl.num_txns
    Dm=delta_matrix(T,n); conf = Dm > -10**6
    D = np.where(conf, Dm, 0)
    L=[t[0] for t in T]
    rnd=random.Random(int(sys.argv[3]) if len(sys.argv)>3 else 0)
    seq=list(range(n)); rnd.shuffle(seq)
    s0=starts(T,nk,seq); M=cost(T,nk,seq)
    print('random start M',M)
    ts=TS(D,conf,L,M,s0,rnd)
    print('penalty at start', ts.total())
    t_end=time.time()+secs
    while time.time()<t_end:
        M-=1
        ts.set_M(M, ts.s)
        f,it=ts.run(10**9, t_end)
        if f>0: print('M',M,'failed', f); break
        order = order_from_starts(ts.s, D, conf)
        real = cost(T,nk,order)
        print('M',M,'feasible after',it,'its; real makespan',real, 'check', wl.get_opt_seq_cost(order), time.strftime('%X'), flush=True)
