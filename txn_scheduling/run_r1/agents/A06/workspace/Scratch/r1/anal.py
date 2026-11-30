import sys,json; sys.path.insert(0,'/workspace/Scratch/r1'); sys.path.insert(0,'/app')
from eng import *; from layer import dpair, NEG; from txn_simulator import Workload; import workloads
name=sys.argv[1]; seq=json.load(open(sys.argv[2]))
w=Workload(getattr(workloads,name)); T,L,K=prep(w); D=dpair(T,L); n=len(seq)
s=[]; par=[]
for j in range(n):
    v=0; pb=-1
    for i in range(j):
        d=D[seq[i]][seq[j]]
        if d>NEG and s[i]+d>v: v=s[i]+d; pb=i
    s.append(v); par.append(pb)
M=max(s[j]+L[seq[j]] for j in range(n)); print('M',M)
print('starts along order:',s)
last=max(range(n),key=lambda j:s[j]+L[seq[j]]); path=[]
x=last
while x!=-1: path.append(x); x=par[x]
path.reverse(); print('critical path len',len(path),'positions',path)
print('steps',[s[path[k+1]]-s[path[k]] for k in range(len(path)-1)])
import collections
print('consecutive d hist',sorted(collections.Counter(D[seq[k]][seq[k+1]] for k in range(n-1)).items()))
print('start diffs consecutive',sorted(collections.Counter(s[k+1]-s[k] for k in range(n-1)).items()))
