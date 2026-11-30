import sys, random, time, math
from fig import *
def block_insert(E, seq, s, q, X, rng):
    """best position for ordered block X in seq. returns p, makespan."""
    m = len(seq); b = len(X); D = E.D; L = E.L
    M0 = max(a + c for a, c in zip(s, q)) if m else NEG
    # inner delays
    inner = [[D[X[i]][X[j]] for j in range(b)] for i in range(b)]
    # suffix tails B[p][i] = max_{j>=p} D[x_i][seq_j] + q_j
    Bs = [[0]*b for _ in range(m + 1)]
    cur = [NEG]*b; Bs[m] = cur[:]
    rows = [D[x] for x in X]
    for j in range(m - 1, -1, -1):
        v = seq[j]; qj = q[j]
        for i in range(b):
            y = rows[i][v] + qj
            if y > cur[i]: cur[i] = y
        Bs[j] = cur[:]
    cols = [E.Dc[x] for x in X]
    A = [1]*b; bestkey = None; cands = []
    Lx = [L[x] - 1 for x in X]
    for p in range(m + 1):
        if p > 0:
            u = seq[p-1]; su = s[p-1]
            for i in range(b):
                y = su + cols[i][u]
                if y > A[i]: A[i] = y
        h = A[:]
        for i in range(1, b):
            hi = h[i]
            for l in range(i):
                y = h[l] + inner[l][i]
                if y > hi: hi = y
            h[i] = hi
        Bp = Bs[p]; tl = [0]*b
        for i in range(b - 1, -1, -1):
            t = Lx[i] if Lx[i] > Bp[i] else Bp[i]
            for l in range(i + 1, b):
                y = inner[i][l] + tl[l]
                if y > t: t = y
            tl[i] = t
        thr = max(h[i] + tl[i] for i in range(b))
        v = thr if thr > M0 else M0
        key = v * 4096 + thr
        if bestkey is None or key < bestkey: bestkey = key; cands = [p]
        elif key == bestkey: cands.append(p)
    return cands[rng.randrange(len(cands))], bestkey >> 12
def hig(E, seq, secs, rng, kmin, kmax, temp, lb, pblk, bmin, bmax):
    n = len(seq); s, P, q, Q = E.full(seq)
    cur = max(a + b for a, b in zip(s, q)); best, bseq = cur, seq[:]
    t0 = time.time(); it = 0; hist = []
    while time.time() - t0 < secs and best > lb:
        it += 1
        if rng.random() < pblk:
            b = rng.randint(bmin, bmax); i = rng.randrange(n - b + 1)
            X = seq[i:i+b]; rest = seq[:i] + seq[i+b:]
            rs, rP, rq, rQ = E.full(rest)
            p, c = block_insert(E, rest, rs, rq, X, rng)
            rest = rest[:p] + X + rest[p:]
        else:
            k = rng.randint(kmin, kmax)
            rem = set(rng.sample(range(n), k))
            rest = [t for i, t in enumerate(seq) if i not in rem]; out = [seq[i] for i in rem]; rng.shuffle(out)
            rs, rP, rq, rQ = E.full(rest)
            for t in out:
                p, c = E.best_insert(rest, rs, rq, t, rng)
                rest.insert(p, t); rs.insert(p, 0); rP.insert(p, 0); rq.insert(p, 0); rQ.insert(p, 0)
                E.heads_from(rest, rs, rP, p); E.tails_to(rest, rq, rQ, p)
        if c <= cur or rng.random() < math.exp((cur - c) / temp):
            seq, cur = rest, c
            if c < best: best, bseq = c, seq[:]; hist.append((round(time.time() - t0), c))
    return best, bseq, it, hist
if __name__ == '__main__':
    W = {'1': WORKLOAD_1, '2': WORKLOAD_2, '3': WORKLOAD_3}[sys.argv[1]]
    secs, seed, T, pblk, bmin, bmax = float(sys.argv[2]), int(sys.argv[3]), float(sys.argv[4]), float(sys.argv[5]), int(sys.argv[6]), int(sys.argv[7])
    rng = random.Random(seed); w = Workload(W); D, L, lb = C._delay_matrix(w); n = w.num_txns
    E = Eng(D, L)
    for _ in range(30):
        seq = rng.sample(range(n), n); b = rng.randint(1, 6); i = rng.randrange(n - b + 1)
        X = seq[i:i+b]; rest = seq[:i] + seq[i+b:]; s, P, q, Q = E.full(rest)
        p, c = block_insert(E, rest, s, q, X, rng)
        assert c == w.get_opt_seq_cost(rest[:p] + X + rest[p:])
        assert all(c <= w.get_opt_seq_cost(rest[:pp] + X + rest[pp:]) for pp in rng.sample(range(n - b + 1), 5))
    seq = C._construct(D, L, n, rng)
    b, bs, it, hist = hig(E, seq, secs, rng, 4, 10, T, lb, pblk, bmin, bmax)
    assert w.get_opt_seq_cost(bs) == b
    print(sys.argv[1:], 'hig', b, 'it', it, hist[-4:])
