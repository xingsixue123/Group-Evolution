import sys, random, time
sys.path.insert(0, '/app'); sys.path.insert(0, '/workspace/Scratch')
import numpy as np
NEG = -10**6

def build_np(wl):
    n = wl.num_txns
    L = np.array([wl.txns[t][0][3] if wl.txns[t] else 1 for t in range(n)], dtype=np.int64)
    acc = []
    for t in range(n):
        d = {}
        for (ty, k, p, _) in wl.txns[t]:
            d.setdefault(k, []).append((ty, p))
        acc.append(d)
    W = np.full((n, n), NEG, dtype=np.int64)
    for i in range(n):
        for j in range(n):
            if i == j: continue
            best = NEG
            for k, oi in acc[i].items():
                oj = acc[j].get(k)
                if not oj: continue
                for (ti, pi) in oi:
                    for (tj, pj) in oj:
                        if (ti == 'w' or tj == 'w') and pi - pj + 1 > best: best = pi - pj + 1
            W[i, j] = best
    return L, W

def heads(seq, W):
    n = len(seq); Wp = W[np.ix_(seq, seq)]; S = np.ones(n, dtype=np.int64)
    for k in range(1, n):
        v = (S[:k] + Wp[:k, k]).max()
        if v > 1: S[k] = v
    return S

def tails(seq, W, L):
    n = len(seq); Wp = W[np.ix_(seq, seq)]; Q = L[seq] - 1
    for k in range(n - 2, -1, -1):
        v = (Wp[k, k+1:] + Q[k+1:]).max()
        if v > Q[k]: Q[k] = v
    return Q

def cost(seq, W, L):
    S = heads(seq, W); return int((S + L[seq] - 1).max())

def insertion_costs(rest, t, W, L):
    """makespan of inserting t at each position p=0..len(rest) of the order rest (t not in rest)"""
    rest = np.asarray(rest)
    S = heads(rest, W); Q = tails(rest, W, L)
    M0 = int((S + L[rest] - 1).max()) if len(rest) else 0
    A = S + W[rest, t]                       # head contribution if rest[m] before t
    H = np.empty(len(rest) + 1, dtype=np.int64); H[0] = 1
    H[1:] = np.maximum(np.maximum.accumulate(A), 1)
    B = W[t, rest] + Q                       # tail contribution if t before rest[m]
    T = np.empty(len(rest) + 1, dtype=np.int64); T[-1] = L[t] - 1
    T[:-1] = np.maximum(np.maximum.accumulate(B[::-1])[::-1], L[t] - 1)
    return np.maximum(M0, H + T)

if __name__ == '__main__':
    from txn_simulator import Workload
    import workloads as Wk
    for name in ['WORKLOAD_1', 'WORKLOAD_2', 'WORKLOAD_3']:
        wl = Workload(getattr(Wk, name)); n = wl.num_txns
        L, W = build_np(wl); bad = 0
        for trial in range(100):
            seq = list(range(n)); random.shuffle(seq)
            if cost(np.array(seq), W, L) != wl.get_opt_seq_cost(seq): bad += 1
            t = seq.pop(random.randrange(n))
            ic = insertion_costs(seq, t, W, L)
            for p in random.sample(range(n), 5):
                if ic[p] != wl.get_opt_seq_cost(seq[:p] + [t] + seq[p:]): bad += 1
        t0 = time.time()
        for _ in range(200): insertion_costs(seq, t, W, L)
        print(name, 'mismatches', bad, 'insertion-scan ms', round((time.time() - t0) / 200 * 1000, 3))
