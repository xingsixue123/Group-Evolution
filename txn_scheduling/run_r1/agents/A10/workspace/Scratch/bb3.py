# B&B over order prefixes (class-based), target horizon H; general per-key unit-job LB with release + tails
import sys, time
sys.path.insert(0,'/app')
from txn_simulator import Workload
from workloads import *
sys.setrecursionlimit(100000)

def prep(w):
    sigs={}; cls=[]; members=[]
    for i,t in enumerate(w.txns):
        sg=tuple((o,k,p) for (o,k,p,_) in t)
        if sg not in sigs: sigs[sg]=len(cls); cls.append((sg,t[0][3])); members.append([])
        members[sigs[sg]].append(i)
    keys={}
    C=[]
    for sg,L in cls:
        rd=[];wr=[]
        for o,k,p in sg:
            ki=keys.setdefault(k,len(keys))
            (wr if o=='w' else rd).append((ki,p))
        C.append((rd,wr,L))
    return C,members,len(keys)

def solve(w,H,tlimit=60):
    C,members,nk=prep(w); nc=len(C)
    cnt=[len(m) for m in members]
    W=[-10**6]*nk; A=[-10**6]*nk   # last write time, last access time
    writers_of=[[c for c in range(nc) if any(k2==kk for k2,_ in C[c][1])] for kk in range(nk)]
    seen=set(); t0=time.time(); nodes=[0]; order=[]
    def start_of(c):
        rd,wr,L=C[c]; s=1
        for k,p in rd: s=max(s,W[k]+2-p)
        for k,p in wr: s=max(s,A[k]+2-p)
        return s
    def lb():
        # earliest start of each remaining class; per key unit-job machine with release r=s+p-1, tail q=L-p
        est=[start_of(c) if cnt[c] else None for c in range(nc)]
        best=0
        for c in range(nc):
            if cnt[c]: best=max(best,est[c]+C[c][2]-1)
        for k in range(nk):
            jobs=[]
            for c in writers_of[k]:
                if cnt[c]:
                    for (kk,p) in C[c][1]:
                        if kk==k: jobs+= [(est[c]+p-1, C[c][2]-p)]*cnt[c]
            if len(jobs)<2: continue
            # Jackson: unit jobs, at each time pick released with largest tail
            jobs.sort(); import heapq
            h=[]; i=0; t=max(A[k]+1, jobs[0][0]); m=0
            while i<len(jobs) or h:
                if not h and t<jobs[i][0]: t=jobs[i][0]
                while i<len(jobs) and jobs[i][0]<=t: heapq.heappush(h,-jobs[i][1]); i+=1
                q=-heapq.heappop(h); m=max(m,t+q); t+=1
            best=max(best,m)
        return best
    def dfs(depth):
        nodes[0]+=1
        if nodes[0]%2000==0 and time.time()-t0>tlimit: raise TimeoutError
        if depth==len(w.txns): return True
        key=(tuple(cnt),tuple(W),tuple(A))
        if key in seen: return False
        if lb()>H: seen.add(key); return False
        cands=[]
        for c in range(nc):
            if cnt[c]:
                s=start_of(c)
                if s+C[c][2]-1<=H: cands.append((s,c))
        cands.sort()
        for s,c in cands:
            rd,wr,L=C[c]; sv=[]
            for k,p in rd: sv.append((k,W[k],A[k])); A[k]=max(A[k],s+p-1)
            for k,p in wr: sv.append((k,W[k],A[k])); W[k]=s+p-1; A[k]=max(A[k],s+p-1)
            cnt[c]-=1; order.append(c)
            if dfs(depth+1): return True
            order.pop(); cnt[c]+=1
            for k,a,b in reversed(sv): W[k]=a; A[k]=b
        seen.add(key); return False
    try: r=dfs(0)
    except TimeoutError: return None,nodes[0]
    if not r: return False,nodes[0]
    ptr=[0]*nc; seq=[]
    for c in order: seq.append(members[c][ptr[c]]); ptr[c]+=1
    return seq,nodes[0]

if __name__=='__main__':
    wl={'1':WORKLOAD_1,'2':WORKLOAD_2,'3':WORKLOAD_3}[sys.argv[1]]; w=Workload(wl)
    for H in map(int,sys.argv[2].split(',')):
        t=time.time(); r,nodes=solve(w,H,float(sys.argv[3]))
        msg='timeout' if r is None else ('INFEASIBLE' if r is False else 'feasible cost %d'%w.get_opt_seq_cost(r))
        print('H',H,msg,'nodes',nodes,'%.1fs'%(time.time()-t),flush=True)
