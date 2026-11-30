import sys,time
from fast import *
from collections import Counter
name=sys.argv[1]; width=int(sys.argv[2]); alpha=float(sys.argv[3])
wl=Workload(WL[name]); T,K=compile_wl(wl); n=len(T)
# group txn types
sig={}
for j,(r,w,Ln) in enumerate(T): sig.setdefault((tuple(r),tuple(w),Ln),[]).append(j)
types=list(sig.keys()); ids=[sig[t] for t in types]
NEG=-10**6
start=(tuple(len(x) for x in ids), tuple([NEG]*K), tuple([NEG]*K), 0, ())
beam=[start]
t0=time.time()
for step in range(n):
    cand={}
    for (cnt,mw,ma,M,hist) in beam:
        for ti,c in enumerate(cnt):
            if c==0: continue
            r,w,Ln=types[ti]; s=1
            for k,p in r:
                v=mw[k]+2-p
                if v>s:s=v
            for k,p in w:
                v=ma[k]+2-p
                if v>s:s=v
            nmw=list(mw); nma=list(ma)
            for k,p in r:
                t=s+p-1
                if t>nma[k]: nma[k]=t
            for k,p in w:
                t=s+p-1
                if t>nma[k]: nma[k]=t
                if t>nmw[k]: nmw[k]=t
            nM=max(M,s+Ln-1)
            nc=list(cnt); nc[ti]-=1
            key=(tuple(nc),tuple(nmw),tuple(nma))
            if key in cand and cand[key][3]<=nM: continue
            cand[key]=(tuple(nc),tuple(nmw),tuple(nma),nM,(hist,ti))
    def score(st):
        cnt,mw,ma,M,h=st
        return M+alpha*sum(max(x,0) for x in ma)/K
    beam=sorted(cand.values(),key=score)[:width]
best=min(beam,key=lambda s:s[3])
# reconstruct
h=best[4]; seqt=[]
while h: h,ti=h; seqt.append(ti)
seqt.reverse(); pools=[list(x) for x in ids]; seq=[pools[ti].pop() for ti in seqt]
print(name,width,alpha,'beam M',best[3],'check',wl.get_opt_seq_cost(seq),'time',round(time.time()-t0,1))
