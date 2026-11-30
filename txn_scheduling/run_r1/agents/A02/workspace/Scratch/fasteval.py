import sys, json, random
sys.path.insert(0,'/app')
from txn_simulator import Workload
from workloads import WORKLOAD_1, WORKLOAD_2, WORKLOAD_3

def compile_wl(wl):
    keyid = {}
    T = []
    for txn in wl.txns:
        ops = []
        L = txn[0][3] if txn else 0
        for (t,k,p,l) in txn:
            if k not in keyid: keyid[k] = len(keyid)
            ops.append((keyid[k], p-1, t=='w'))
        T.append((L, ops))
    return T, len(keyid)

def cost(T, nk, seq):
    NEG = -10**9
    lw = [NEG]*nk   # last write time
    mx = [NEG]*nk   # max time
    M = 0
    for i in seq:
        L, ops = T[i]
        s = 1
        for k,p,w in ops:
            if w:
                if mx[k] != NEG:
                    v = mx[k] + 1 - p
                    if v > s: s = v
            else:
                if lw[k] != NEG:
                    v = lw[k] + 1 - p
                    if v > s: s = v
        for k,p,w in ops:
            t = s + p
            if w: lw[k] = t
            if t > mx[k]: mx[k] = t
        e = s + L - 1
        if e > M: M = e
    return M

if __name__ == '__main__':
    for W in (WORKLOAD_1, WORKLOAD_2, WORKLOAD_3):
        wl = Workload(W); T,nk = compile_wl(wl)
        n = wl.num_txns
        for trial in range(300):
            seq = list(range(n)); random.shuffle(seq)
            m = random.randint(1,n); seq = seq[:m] if trial%3==0 else seq
            a = wl.get_opt_seq_cost(seq); b = cost(T,nk,seq)
            assert a==b, (a,b,seq)
        print('ok')
