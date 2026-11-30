import sys, random, time
sys.path.insert(0, '/app'); sys.path.insert(0, '/workspace/Scratch')
import numpy as np
from fast import build_np, cost, insertion_costs, heads, tails
from txn_simulator import Workload
import workloads as Wk

def scan(rest, t, W, L):
    rest = np.asarray(rest); S = heads(rest, W); Q = tails(rest, W, L)
    M0 = int((S + L[rest] - 1).max())
    A = S + W[rest, t]; H = np.empty(len(rest)+1, dtype=np.int64); H[0] = 1
    H[1:] = np.maximum(np.maximum.accumulate(A), 1)
    B = W[t, rest] + Q; T = np.empty(len(rest)+1, dtype=np.int64); T[-1] = L[t]-1
    T[:-1] = np.maximum(np.maximum.accumulate(B[::-1])[::-1], L[t]-1)
    return np.maximum(M0, H+T), H+T

def sec(seq, W, L, mode, M):
    a = np.asarray(seq); S = heads(a, W); Q = tails(a, W, L); P = S + Q
    if mode == 'crit': return int((P == M).sum())
    if mode == 'soft': return float(np.exp(1.0*(P - M)).sum())
    if mode == 'top': return tuple(np.sort(S + L[a] - 1)[::-1][:10])

def construct(n, W, L, rng):
    order = list(range(n)); rng.shuffle(order); seq = [order[0]]
    for t in order[1:]:
        ic = insertion_costs(seq, t, W, L); m = ic.min(); ps = np.flatnonzero(ic == m)
        seq.insert(int(ps[rng.randrange(len(ps))]), t)
    return seq

def search(W, L, n, secs, rng, variant, K=4):
    seq = construct(n, W, L, rng); cur = cost(np.array(seq), W, L)
    cs = sec(seq, W, L, variant, cur) if variant in ('crit','soft','top') else 0
    best, bseq = cur, seq[:]; t0 = time.time(); it = 0; last = 0
    while time.time() - t0 < secs:
        it += 1
        i = rng.randrange(n); t = seq.pop(i)
        ic, thr = scan(seq, t, W, L); m = int(ic.min()); ps = np.flatnonzero(ic == m)
        if variant == 'v0':
            p = int(ps[rng.randrange(len(ps))])
        elif variant == 'v1':
            sub = thr[ps]; ps2 = ps[sub == sub.min()]; p = int(ps2[rng.randrange(len(ps2))])
        else:
            cand = list(ps); rng.shuffle(cand); cand = cand[:K]
            if i not in cand and ic[i] == m: cand.append(i)
            bestp, bests = None, None
            for p in cand:
                s2 = seq[:p] + [t] + seq[p:]; v = sec(s2, W, L, variant, m)
                if m < cur: v = v  # new level
                if bests is None or v < bests or (v == bests and rng.random() < 0.5): bestp, bests = p, v
            if m == cur and ic[i] == m and bests is not None and bests > cs:
                # keep the old position unless better/equal secondary
                bestp, bests = i, cs
            p = bestp; cs = bests
        seq.insert(p, t); cur = m
        if cur < best: best, bseq, last = cur, seq[:], it
        if it - last > 3000:
            seq = bseq[:]; a = rng.randrange(n-8); seg = seq[a:a+8]; rng.shuffle(seg); seq[a:a+8] = seg
            cur = cost(np.array(seq), W, L); last = it
            if variant in ('crit','soft','top'): cs = sec(seq, W, L, variant, cur)
    return best, it

if __name__ == '__main__':
    name, variant, seed, secs = sys.argv[1], sys.argv[2], int(sys.argv[3]), float(sys.argv[4])
    wl = Workload(getattr(Wk, name)); n = wl.num_txns; L, W = build_np(wl)
    b, it = search(W, L, n, secs, random.Random(seed), variant)
    print(name, variant, seed, 'best', b, 'iters', it, flush=True)
