import random

from txn_simulator import Workload
from workloads import WORKLOAD_1, WORKLOAD_2, WORKLOAD_3

# EVOLVE-BLOCK-START
import math
import time
import numpy as np

_T_FIRST = [None]
_TOTAL_BUDGET = 540.0

NEGI = -10**6

def dmatrix(workload):
    """D[i,j] = smallest start offset of j after i if i precedes j and they conflict (max over conflicting op
    pairs of p_i - p_j + 1); NEGI if they do not conflict. The simulator's makespan is the longest path."""
    n = workload.num_txns
    ops = [[(o, k, p) for (o, k, p, _) in t] for t in workload.txns]
    L = np.array([t[0][3] if t else 1 for t in workload.txns], dtype=np.int64)
    D = np.full((n, n), NEGI, dtype=np.int64)
    bykey = {}
    for i in range(n):
        for (o, k, p) in ops[i]:
            bykey.setdefault(k, []).append((i, o, p))
    for k, lst in bykey.items():
        for (i, oi, pi) in lst:
            for (j, oj, pj) in lst:
                if i != j and (oi == 'w' or oj == 'w'):
                    v = pi - pj + 1
                    if v > D[i, j]: D[i, j] = v
    return D, L

NEG = -10**9
def compile_ops(workload):
    cnt = {}
    for t in workload.txns:
        for (o, k, p, _) in t: cnt[k] = cnt.get(k, 0) + 1
    keys = {}; T = []
    for t in workload.txns:
        rd = []; wr = []
        for (o, k, p, _) in t:
            if cnt[k] < 2: continue
            ki = keys.setdefault(k, len(keys))
            (wr if o == 'w' else rd).append((ki, p))
        T.append((tuple(rd), tuple(wr), t[0][3] if t else 1))
    return T, max(1, len(keys))

def heads_tails_py(R, T, nk):
    """Start s_i (longest path to i) and tail q_i (longest path from the start of i to the end) of every txn of
    the order R, with per-key frontiers: forward as in the simulator, backward symmetrically."""
    W = [NEG] * nk; A = [NEG] * nk; s = []
    for j in R:
        rd, wr, L = T[j]; st = 1
        for k, p in rd:
            v = W[k] - p + 2
            if v > st: st = v
        for k, p in wr:
            v = A[k] - p + 2
            if v > st: st = v
        for k, p in rd:
            t = st + p - 1
            if t > A[k]: A[k] = t
        for k, p in wr:
            t = st + p - 1
            W[k] = t
            if t > A[k]: A[k] = t
        s.append(st)
    RW = [NEG] * nk; RR = [NEG] * nk; q = [0] * len(R)
    for idx in range(len(R) - 1, -1, -1):
        rd, wr, L = T[R[idx]]; v = L - 1
        for k, p in rd:
            x = p + 1 + RW[k]
            if x > v: v = x
        for k, p in wr:
            x = p + 1 + (RW[k] if RW[k] > RR[k] else RR[k])
            if x > v: v = x
        for k, p in rd:
            x = v - p
            if x > RR[k]: RR[k] = x
        for k, p in wr:
            x = v - p
            if x > RW[k]: RW[k] = x
        q[idx] = v
    return s, q


def compile2(T, nk):
    """T entries (rd, wr, L) -> fast forms. F = W (0..nk-1) + A (nk..2nk-1); B = RW (0..nk-1) + RR (nk..2nk-1)."""
    out = []
    for rd, wr, L in T:
        cons = tuple([(k, p - 2) for k, p in rd] + [(nk + k, p - 2) for k, p in wr])   # start >= F[i] - off
        rdu = tuple((nk + k, p - 1) for k, p in rd)                                    # A[k] = max(A[k], s + p - 1)
        wru = tuple((k, nk + k, p - 1) for k, p in wr)                                 # W[k] = A[k] = s + p - 1
        bcons = tuple([(k, p + 1) for k, p in rd] + [(k, p + 1) for k, p in wr] + [(nk + k, p + 1) for k, p in wr])
        brd = tuple((nk + k, p) for k, p in rd)                                        # RR[k] = max(RR[k], v - p)
        bwr = tuple((k, nk + k, p) for k, p in wr)                                     # RW[k] = v - p ; RR[k] = NEG
        out.append((cons, rdu, wru, L - 1, bcons, brd, bwr))
    return out

def ht2(R, C, nk):
    F = [NEG] * (2 * nk); s = []
    app = s.append
    for j in R:
        cons, rdu, wru, Lm, _, _, _ = C[j]
        st = 1
        for i, o in cons:
            v = F[i] - o
            if v > st: st = v
        for a, b, o in wru:
            F[a] = F[b] = st + o
        for i, o in rdu:
            t = st + o
            if t > F[i]: F[i] = t
        app(st)
    B = [NEG] * (2 * nk); q = [0] * len(R)
    for idx in range(len(R) - 1, -1, -1):
        _, _, _, Lm, bcons, brd, bwr = C[R[idx]]
        v = Lm
        for i, o in bcons:
            x = B[i] + o
            if x > v: v = x
        for a, b, o in bwr:
            B[a] = v - o; B[b] = NEG
        for i, o in brd:
            x = v - o
            if x > B[i]: B[i] = x
        q[idx] = v
    return s, q

_CT = {}
LOG = []

def heads_tails(R, D, L):
    C, nk = _CT['C'], _CT['nk']
    s, q = ht2(R, C, nk)
    return np.array(s, dtype=np.int64), np.array(q, dtype=np.int64), np.array(R, dtype=np.int64)

def scan(t, s, q, Ra, D, L):
    """Exact insertion scan. Inserting t into the order Ra only adds paths through t, so the makespan of
    Ra[:p] + [t] + Ra[p:] is max(M(Ra), H_p + T_p) with H_p = max(1, max_{i<p} s_i + D[i,t]) (head of t) and
    T_p = max(L_t - 1, max_{j>=p} D[t,j] + q_j) (tail of t); returns H_p + T_p for every p = 0..m."""
    m = len(Ra)
    a = s + D[Ra, t]                      # head candidates
    H = np.empty(m + 1, dtype=np.int64); H[0] = 1
    if m: H[1:] = np.maximum.accumulate(np.maximum(a, 1))
    b = D[t, Ra] + q
    Tt = np.empty(m + 1, dtype=np.int64); Tt[m] = L[t] - 1
    if m: Tt[:m] = np.maximum(np.maximum.accumulate(b[::-1])[::-1], L[t] - 1)
    return H + Tt

def block_scan(B, s, q, Ra, D, L):
    """through-block cost for every insertion position p = 0..len(Ra) of the block B (fixed internal order)."""
    m = len(B); n = len(Ra)
    Hs = []; Ts = []
    for b in B:
        H = np.empty(n + 1, dtype=np.int64); H[0] = 1
        if n: H[1:] = np.maximum.accumulate(np.maximum(s + D[Ra, b], 1))
        T = np.empty(n + 1, dtype=np.int64); T[n] = L[b] - 1
        if n: T[:n] = np.maximum(np.maximum.accumulate((D[b, Ra] + q)[::-1])[::-1], L[b] - 1)
        Hs.append(H); Ts.append(T)
    best = None
    for u in range(m):
        Pu = [None] * m; Pu[u] = 0
        for v in range(u + 1, m):
            val = None
            for w in range(u, v):
                if Pu[w] is not None and D[B[w], B[v]] > NEGI:
                    x = Pu[w] + int(D[B[w], B[v]])
                    if val is None or x > val: val = x
            Pu[v] = val
        for v in range(u, m):
            if Pu[v] is None: continue
            c = Hs[u] + Pu[v] + Ts[v]
            best = c if best is None else np.maximum(best, c)
    return best


def evalfull(R, D, L):
    s, q, Ra = heads_tails(R, D, L)
    sq = s + q
    M = int(sq.max())
    return M, int((sq == M).sum()), int(sq.sum())

def reinsert(R, rem, D, L, rnd, mode, tiebreak=True):
    R = R[:]
    rem = rem[:]
    while rem:
        s, q, Ra = heads_tails(R, D, L)
        MR = int((s + q).max()) if len(R) else 0
        best = None
        for t in rem:
            ct = scan(t, s, q, Ra, D, L)
            c = np.maximum(ct, MR)
            c2 = (c * 1000 + ct) * 1000 + rnd_noise(len(c), rnd) if tiebreak else c * 1000 + rnd_noise(len(c), rnd)
            o = np.argsort(c2, kind='stable')
            b0 = c[o[0]]
            reg = (c[o[1]] - b0) if len(o) > 1 else 0
            key = (-reg, b0) if mode == 'regret' else (b0,)
            if best is None or key < best[0]:
                best = (key, t, int(o[0]))
        _, t, p = best
        R.insert(p, t)
        rem.remove(t)
    return R

_NPR = [None]

def reinsert_approx(R, rem, D, L, rnd, mode):
    """Like reinsert, but heads/tails are updated approximately after each insertion (shift propagation along
    the chain) instead of being recomputed; the result is costed exactly by the caller."""
    R = R[:]
    rem = rem[:]
    s, q, Ra = heads_tails(R, D, L)
    MR = int((s + q).max()) if len(R) else 0
    while rem:
        best = None
        for t in rem:
            ct = scan(t, s, q, Ra, D, L)
            c = np.maximum(ct, MR)
            c2 = (c * 1000 + ct) * 1000 + rnd_noise(len(c), rnd)
            o = np.argsort(c2, kind='stable')
            b0 = c[o[0]]
            reg = (c[o[1]] - b0) if len(o) > 1 else 0
            key = (-reg, b0) if mode == 'regret' else (b0,)
            if best is None or key < best[0]:
                best = (key, t, int(o[0]), ct)
        _, t, p, ct = best
        m = len(Ra)
        # head and tail of t at p
        st = 1 if p == 0 else max(1, int((s[:p] + D[Ra[:p], t]).max()))
        qt = int(L[t] - 1) if p == m else max(int(L[t] - 1), int((D[t, Ra[p:]] + q[p:]).max()))
        if p < m:
            sh = np.maximum.accumulate(np.maximum(st + D[t, Ra[p:]] - s[p:], 0))
            s2 = s[p:] + sh
        else:
            s2 = s[p:]
        if p > 0:
            th = np.maximum.accumulate(np.maximum(D[Ra[:p], t] + qt - q[:p], 0)[::-1])[::-1]
            q1 = q[:p] + th
        else:
            q1 = q[:p]
        s = np.concatenate((s[:p], [st], s2))
        q = np.concatenate((q1, [qt], q[p:]))
        Ra = np.concatenate((Ra[:p], [t], Ra[p:]))
        MR = max(MR, st + qt)
        R.insert(p, t)
        rem.remove(t)
    return R

def rnd_noise(m, rnd):
    g = _NPR[0]
    if g is None:
        g = _NPR[0] = np.random.default_rng(rnd.getrandbits(64))
    return g.random(m) * 999

def lns(seq, D, L, secs, rnd, kmin=3, kmax=12, lb=0, accept='plateau', T0=1.0, T1=0.1, pblock=0.0, bmax=10, reset=0, papprox=0.0):
    """Ruin and recreate: remove 3-12 txns (random, conflicting with a random txn, or a segment of the order),
    reinsert them one at a time at their best exact position (greedy or regret-2), accept if (makespan, number of
    critical txns) does not get worse."""
    n = len(seq)
    cur = seq[:]; curv = evalfull(cur, D, L)
    best = cur[:]; bestv = curv
    t0 = time.time(); it = 0
    conf = [np.nonzero(D[i] > NEGI)[0] for i in range(n)]
    t_imp = time.time()
    while time.time() - t0 < secs and bestv[0] > lb:
        it += 1
        if reset and time.time() - t_imp > reset:
            cur, curv = best[:], bestv; t_imp = time.time()
        k = rnd.randint(kmin, kmax)
        r = rnd.random()
        if r < 0.4:
            rem = rnd.sample(cur, k)
        elif r < 0.7:
            seed = rnd.randrange(n); pool = list(conf[seed])
            rem = [seed] + rnd.sample(pool, min(k - 1, len(pool)))
            rem = list(dict.fromkeys(rem))
        else:
            i = rnd.randrange(n - k + 1); rem = cur[i:i + k]
        if rnd.random() < pblock:
            l = rnd.randint(2, bmax); i = rnd.randrange(n - l + 1)
            B = cur[i:i + l]; R = cur[:i] + cur[i + l:]
            s_, q_, Ra_ = heads_tails(R, D, L)
            c = np.maximum(block_scan(B, s_, q_, Ra_, D, L), int((s_ + q_).max()))
            c2 = c * 1000 + rnd_noise(len(c), rnd)
            p = int(np.argmin(c2))
            new = R[:p] + B + R[p:]
        else:
            R = [x for x in cur if x not in set(rem)]
            rnd.shuffle(rem)
            if rnd.random() < papprox:
                new = reinsert_approx(R, rem, D, L, rnd, 'regret' if rnd.random() < 0.5 else 'greedy')
            else:
                new = reinsert(R, rem, D, L, rnd, 'regret' if rnd.random() < 0.5 else 'greedy')
        v = evalfull(new, D, L)
        if accept == 'sa':
            temp = T0 * (T1 / T0) ** ((time.time() - t0) / secs)
            fv = v[0] + v[1] / n; fc = curv[0] + curv[1] / n
            ok = fv <= fc or rnd.random() < math.exp((fc - fv) / temp)
        else:
            ok = v[:2] <= curv[:2]
        if ok:
            cur, curv = new, v
            if v[:2] < bestv[:2]:
                if v[0] < bestv[0]: LOG.append((round(time.time() - t0, 1), v[0], it)); t_imp = time.time()
                best, bestv = new[:], v
    return bestv[0], best, it


def lower_bound(workload, lens):
    """Simple valid lower bound: longest transaction, and for each key the chain of its writers
    (pairwise conflicting, so their starts are separated by at least the smallest pairwise minimum offset)."""
    n = workload.num_txns
    lb = max(lens)
    writers = {}
    for i, t in enumerate(workload.txns):
        for (o, k, p, _) in t:
            if o == 'w':
                writers.setdefault(k, set()).add(i)
    pos = [[(o, k, p) for (o, k, p, _) in t] for t in workload.txns]
    def dmin(i, j):
        best = None
        for (oi, ki, pi) in pos[i]:
            for (oj, kj, pj) in pos[j]:
                if ki == kj and (oi == 'w' or oj == 'w'):
                    v = pi - pj + 1
                    if best is None or v > best:
                        best = v
        return best
    for k, S in writers.items():
        S = sorted(S)
        if len(S) < 2 or len(S) > 60:
            continue
        sep = None
        for a in range(len(S)):
            for b in range(a + 1, len(S)):
                v = min(dmin(S[a], S[b]), dmin(S[b], S[a]))
                if sep is None or v < sep:
                    sep = v
        sep = max(sep, 0)
        minL = min(lens[i] for i in S)
        lb = max(lb, 1 + (len(S) - 1) * sep + minL - 1)
    return lb



def get_best_schedule(workload, num_seqs):
    now = time.time()
    if _T_FIRST[0] is None:
        _T_FIRST[0] = now
    n = workload.num_txns
    D, L = dmatrix(workload)
    _CT['T'], _CT['nk'] = compile_ops(workload)
    nops = sum(len(t) for t in workload.txns)
    remaining = _TOTAL_BUDGET - (now - _T_FIRST[0]) - 10.0
    budget = max(5.0, min(90.0 + 0.13 * nops, remaining))
    lb = lower_bound(workload, [int(x) for x in L])
    rnd = random.Random()
    order = list(range(n))
    rnd.shuffle(order)
    seq = reinsert([], order, D, L, rnd, 'greedy')
    best, bestseq, _ = lns(seq, D, L, now + budget - time.time(), rnd, lb=lb)
    assert sorted(bestseq) == list(range(n))
    return best, bestseq

# EVOLVE-BLOCK-END

def get_random_costs():
    workload_size = 100
    workload = Workload(WORKLOAD_1)

    makespan1, schedule1 = get_best_schedule(workload, 10)
    cost1 = workload.get_opt_seq_cost(schedule1)

    workload2 = Workload(WORKLOAD_2)
    makespan2, schedule2 = get_best_schedule(workload2, 10)
    cost2 = workload2.get_opt_seq_cost(schedule2)

    workload3 = Workload(WORKLOAD_3)
    makespan3, schedule3 = get_best_schedule(workload3, 10)
    cost3 = workload3.get_opt_seq_cost(schedule3)
    print(cost1, cost2, cost3)
    return cost1 + cost2 + cost3, [schedule1, schedule2, schedule3]


if __name__ == "__main__":
    makespan, schedule = get_random_costs()
    print(f"Makespan: {makespan}")
