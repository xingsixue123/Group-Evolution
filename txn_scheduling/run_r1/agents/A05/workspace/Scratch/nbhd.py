import sys, random, time
sys.path.insert(0, '/app'); sys.path.insert(0, '/workspace/Scratch')
import numpy as np
NEG = -10**6

def relocate_matrix(seq, W, L):
    """C[r, g] = makespan after moving the txn at position r to just before position g (g = n: end)."""
    seq = np.asarray(seq); n = len(seq)
    Wp = W[np.ix_(seq, seq)]; Lp = L[seq]
    SR = np.full((n, n), NEG, dtype=np.int64)
    SR[:, 0] = 1; SR[0, 0] = NEG
    for k in range(1, n):
        v = (SR[:, :k] + Wp[:k, k]).max(axis=1)
        np.maximum(v, 1, out=v); v[k] = NEG; SR[:, k] = v
    QR = np.full((n, n), NEG, dtype=np.int64)
    QR[:, n-1] = Lp[n-1] - 1; QR[n-1, n-1] = NEG
    for k in range(n-2, -1, -1):
        v = (QR[:, k+1:] + Wp[k, k+1:]).max(axis=1)
        np.maximum(v, Lp[k] - 1, out=v); v[k] = NEG; QR[:, k] = v
    MR = (SR + Lp[None, :] - 1).max(axis=1)
    A = SR + Wp.T
    H = np.empty((n, n+1), dtype=np.int64); H[:, 0] = 1
    H[:, 1:] = np.maximum(np.maximum.accumulate(A, axis=1), 1)
    B = Wp + QR
    T = np.empty((n, n+1), dtype=np.int64); T[:, n] = Lp - 1
    T[:, :n] = np.maximum(np.maximum.accumulate(B[:, ::-1], axis=1)[:, ::-1], (Lp - 1)[:, None])
    C = np.maximum(MR[:, None], H + T)
    return C, MR

def apply_move(seq, r, g):
    seq = list(seq); t = seq[r]
    if g > r: return seq[:r] + seq[r+1:g] + [t] + seq[g:]
    return seq[:g] + [t] + seq[g:r] + seq[r+1:]

if __name__ == '__main__':
    from txn_simulator import Workload
    import workloads as Wk
    exec(open('/workspace/Scratch/c1/block.py').read().split('def get_best_schedule')[0])
    for name in ['WORKLOAD_1', 'WORKLOAD_2', 'WORKLOAD_3']:
        wl = Workload(getattr(Wk, name)); n = wl.num_txns; W, L, acc = _build(wl); bad = 0
        for trial in range(5):
            seq = list(range(n)); random.shuffle(seq)
            C, MR = relocate_matrix(seq, W, L)
            for _ in range(40):
                r = random.randrange(n); g = random.randrange(n+1)
                if C[r, g] != wl.get_opt_seq_cost(apply_move(seq, r, g)): bad += 1
        t0 = time.time()
        for _ in range(50): relocate_matrix(seq, W, L)
        print(name, 'mismatches', bad, 'ms per full matrix', round((time.time()-t0)/50*1000, 2))
