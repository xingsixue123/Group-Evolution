from tspace import *
wl=Workload(WORKLOAD_1); T,nk=compile_wl(wl); n=100
Dm=delta_matrix(T,n); conf=Dm>-10**6; D=np.where(conf,Dm,0); L=[t[0] for t in T]
rnd=random.Random(1); seq=list(range(n)); rnd.shuffle(seq)
ts=TS(D,conf,L,cost(T,nk,seq),starts(T,nk,seq),rnd)
ts.set_M(165, ts.s); f,it=ts.run(10**6, time.time()+60); print('f',f,it)
s=ts.s
# verify pairwise
bad=0
for i in range(n):
    for j in range(n):
        if i<j and conf[i,j]:
            if not (s[j]-s[i]>=D[i,j] or s[i]-s[j]>=D[j,i]): bad+=1
print('pair violations', bad)
order=sorted(range(n),key=lambda i:s[i])
s2=starts(T,nk,order)
for idx,j in enumerate(order):
    if s2[j]>s[j]:
        print('first late', j, s[j], s2[j]); 
        for i in order[:idx]:
            if conf[i,j] and s2[i]+D[i,j]>s[j]: print('  pred',i,'s',s[i],'s2',s2[i],'D',D[i,j], 'Dji', D[j,i])
        break
