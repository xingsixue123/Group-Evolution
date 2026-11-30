import sys; sys.path.insert(0,'.')
from fast2 import *
from fastsim import build as buildD
wl=Workload(WORKLOAD_1); T,nk=compile_wl(wl); Lr,D=buildD(wl)
b,seq,it=sa(T,nk,40,3); print('SA40 best',b)
pos={t:i for i,t in enumerate(seq)}
S={}; preds={}
for j in seq:
    s=1; P=[]
    for i in seq[:pos[j]]:
        if D[i,j]>-10**5:
            v=S[i]+D[i,j]
            if v>s: s=v; P=[i]
            elif v==s: P.append(i)
    S[j]=s; preds[j]=P if s>1 else []
ends=[S[j]+15 for j in seq]; M=max(ends)
crit_end=[j for j in seq if S[j]+15==M]
print('makespan',M,'txns ending at makespan',len(crit_end))
# count critical chains and length of one
import functools
@functools.lru_cache(None)
def nch(j): return 1 if not preds[j] else sum(nch(i) for i in preds[j])
@functools.lru_cache(None)
def ln(j): return 1 if not preds[j] else 1+max(ln(i) for i in preds[j])
print('number of critical chains',sum(nch(j) for j in crit_end),'max chain length',max(ln(j) for j in crit_end))
crit=set(); stack=list(crit_end)
while stack:
    j=stack.pop()
    if j in crit: continue
    crit.add(j); stack+=preds[j]
print('txns on some critical chain',len(crit))
j=crit_end[0]; ch=[j]
while preds[j]: j=preds[j][0]; ch.append(j)
print('one chain, arc lags:',[int(D[ch[k+1],ch[k]]) for k in range(len(ch)-1)][::-1])
