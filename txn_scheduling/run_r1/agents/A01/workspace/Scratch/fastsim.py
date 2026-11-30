import sys, random
sys.path.insert(0, '/app')
from txn_simulator import Workload
from workloads import WORKLOAD_1, WORKLOAD_2, WORKLOAD_3

def compile_wl(wl):
    keys = {}
    T = []
    for txn in wl.txns:
        ops = []
        L = txn[0][3] if txn else 0
        for (t, k, p, l) in txn:
            ops.append((t == 'w', keys.setdefault(k, len(keys)), p))
        T.append((ops, L))
    return T, len(keys)

def cost(T, nk, seq):
    W = [0]*nk; A = [0]*nk
    ms = 0
    for i in seq:
        ops, L = T[i]
        s = 1
        for (w, k, p) in ops:
            t = (A[k] if w else W[k]) + 1 - p + 1
            if t > s: s = t
        for (w, k, p) in ops:
            t = s + p - 1
            if t > A[k]: A[k] = t
            if w and t > W[k]: W[k] = t
        e = s + L - 1
        if e > ms: ms = e
    return ms

if __name__ == '__main__':
    for name, W_ in [('W1', WORKLOAD_1), ('W2', WORKLOAD_2), ('W3', WORKLOAD_3)]:
        wl = Workload(W_)
        T, nk = compile_wl(wl)
        bad = 0
        for trial in range(300):
            seq = list(range(wl.num_txns)); random.shuffle(seq)
            n = random.randint(1, len(seq)); seq = seq[:n]
            a = wl.get_opt_seq_cost(seq); b = cost(T, nk, seq)
            if a != b: bad += 1
        print(name, 'mismatches', bad)
