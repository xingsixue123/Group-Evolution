import numpy as np
from engine import compile_np
NEG=-10**7
def pack(C):
    C['PK']=np.stack([C['KI'],C['RC'],C['WC'],C['AU'],C['WU']],1)  # (n,5,m)
    return C
def batch_cost2(C, seqs):
    B, n = seqs.shape
    K1 = C['K'] + 1
    PK=C['PK']; LN=C['LN']
    st = np.full((2, B * K1), NEG, dtype=np.int64)  # 0: mw, 1: ma
    mw=st[0]; ma=st[1]
    off = (np.arange(B, dtype=np.int64) * K1)[:, None]
    ends = LN[seqs] - 1
    S = np.empty((B,n),dtype=np.int64)
    for k in range(n):
        P = PK[seqs[:, k]]
        idx = P[:,0] + off
        a = mw[idx]; b = ma[idx]
        s = np.maximum(np.maximum(a + P[:,1], b + P[:,2]).max(1), 1)
        S[:,k]=s
        sc = s[:, None]
        np.maximum(b, sc + P[:,3], out=b); ma[idx] = b
        np.maximum(a, sc + P[:,4], out=a); mw[idx] = a
    return (S + ends).max(1)
