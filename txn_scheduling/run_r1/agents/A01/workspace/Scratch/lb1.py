from dmat import *
import time
wl=Workload(WORKLOAD_1); T,nk=compile_wl(wl); D=dmatrix(T); n=len(T)
C=np.zeros((n+1,n+1)); C[:n,:n]=D; np.fill_diagonal(C,1e6); C[n,n]=1e6
C[n,:n]=0; C[:n,n]=0
val,ans=hungarian(C.tolist())
print('assignment LB on sum d:',val,' => makespan LB', 16+val)
np.save('D1.npy',D)
