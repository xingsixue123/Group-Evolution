import sys, random, time
import numpy as np
from tspace import TS, starts
from fasteval import *
from delta import delta_matrix
wl=Workload(WORKLOAD_3); T,nk=compile_wl(wl); n=100
Dm=delta_matrix(T,n); conf=Dm>-10**6; D=np.where(conf,Dm,0); L=[t[0] for t in T]
M=int(sys.argv[1]); secs=float(sys.argv[2]); rnd=random.Random(int(sys.argv[3]))
seq=list(range(n)); rnd.shuffle(seq)
ts=TS(D,conf,L,M,[rnd.randint(1,M-8) for _ in range(n)],rnd)
f,it=ts.run(10**12, time.time()+secs)
print('M',M,'pairwise penalty',f,'its',it)
