import random

from txn_simulator import Workload
from workloads import WORKLOAD_1, WORKLOAD_2, WORKLOAD_3

# EVOLVE-BLOCK-START
import math
import time

_T_FIRST = [None]
_TOTAL_BUDGET = 540.0


def compile_workload(workload):
    cnt = {}
    for t in workload.txns:
        for (o, k, p, _) in t:
            cnt[k] = cnt.get(k, 0) + 1
    keys = {}
    T = []
    for t in workload.txns:
        rd = []; wr = []
        L = t[0][3] if t else 1
        for (o, k, p, _) in t:
            if cnt[k] < 2:
                continue
            ki = keys.setdefault(k, len(keys))
            (wr if o == 'w' else rd).append((ki, p))
        # stored value per key = op time + 2 ; start bound = stored - p ; update stored = s + p + 1
        T.append((tuple(rd), tuple(wr), L, tuple((k, p + 1) for k, p in rd), tuple((k, p + 1) for k, p in wr)))
    return T, max(1, len(keys))

NEG = -10**9

def evaluate(T, nk, seq, start=0, W=None, A=None, M=0, S=0, snaps=None):
    if W is None:
        W = [NEG] * nk; A = [NEG] * nk
    for idx in range(start, len(seq)):
        if snaps is not None:
            snaps[idx] = (W[:], A[:], M, S)
        rd, wr, L, rdu, wru = T[seq[idx]]
        s = 1
        for k, p in rd:
            v = W[k] - p
            if v > s: s = v
        for k, p in wr:
            v = A[k] - p
            if v > s: s = v
        for k, q in rdu:
            t = s + q
            if t > A[k]: A[k] = t
        for k, q in wru:
            t = s + q
            W[k] = t
            if t > A[k]: A[k] = t
        e = s + L - 1
        S += e
        if e > M: M = e
    return M, S

def evaluate_lim(T, nk, seq, start, W, A, M, S, lim, alpha):
    # returns (M,S) or None if the objective M + alpha*S exceeds lim
    for idx in range(start, len(seq)):
        rd, wr, L, rdu, wru = T[seq[idx]]
        s = 1
        for k, p in rd:
            v = W[k] - p
            if v > s: s = v
        for k, p in wr:
            v = A[k] - p
            if v > s: s = v
        for k, q in rdu:
            t = s + q
            if t > A[k]: A[k] = t
        for k, q in wru:
            t = s + q
            W[k] = t
            if t > A[k]: A[k] = t
        e = s + L - 1
        S += e
        if e > M: M = e
        if M + alpha * S > lim:
            return None
    return M, S

def sa(T, nk, seq, secs, rnd, T0=1.5, T1=0.05, alpha=None, lb=0):
    n = len(seq)
    if alpha is None:
        alpha = 0.5 / (n * n)
    seq = seq[:]
    snaps = [None] * n
    M, S = evaluate(T, nk, seq, snaps=snaps)
    cur = M + alpha * S
    best = M; bestseq = seq[:]
    t0 = time.time(); it = 0
    temp = T0
    while True:
        if (it & 255) == 0:
            el = time.time() - t0
            if el > secs or best <= lb: break
            temp = T0 * (T1 / T0) ** (el / secs)
        it += 1
        r = rnd.random()
        i = rnd.randrange(n)
        if r < 0.6:
            j = rnd.randrange(n - 1)
            if j >= i: j += 1
            new = seq[:]
            x = new.pop(i); new.insert(j, x)
            st = i if i < j else j
        elif r < 0.8:
            j = rnd.randrange(n - 1)
            if j >= i: j += 1
            new = seq[:]
            new[i], new[j] = new[j], new[i]
            st = i if i < j else j
        else:
            l = rnd.randint(2, 6)
            if i + l > n: i = n - l
            blk = seq[i:i + l]
            rest = seq[:i] + seq[i + l:]
            j = rnd.randrange(len(rest) + 1)
            if rnd.random() < 0.3: blk = blk[::-1]
            new = rest[:j] + blk + rest[j:]
            st = i if i < j else j
        lim = cur - temp * math.log(rnd.random() + 1e-300)
        sn = snaps[st]
        res = evaluate_lim(T, nk, new, st, sn[0][:], sn[1][:], sn[2], sn[3], lim, alpha)
        if res is None:
            continue
        seq = new
        M, S = evaluate(T, nk, seq, st, sn[0][:], sn[1][:], sn[2], sn[3], snaps=snaps)
        cur = M + alpha * S
        if M < best:
            best = M; bestseq = seq[:]
    return best, bestseq, it


def lower_bound(workload, T):
    """Simple valid lower bound: longest transaction, and for each key the chain of its writers
    (pairwise conflicting, so their starts are separated by at least the smallest pairwise minimum offset)."""
    n = workload.num_txns
    lb = max(t[2] for t in T)
    writers = {}
    ops = []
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
        minL = min(T[i][2] for i in S)
        lb = max(lb, 1 + (len(S) - 1) * sep + minL - 1)
    return lb


def get_best_schedule(workload, num_seqs):
    now = time.time()
    if _T_FIRST[0] is None:
        _T_FIRST[0] = now
    n = workload.num_txns
    T, nk = compile_workload(workload)
    nops = sum(len(t[0]) + len(t[1]) for t in T)
    remaining = _TOTAL_BUDGET - (now - _T_FIRST[0]) - 20.0
    budget = max(5.0, min(40.0 + 0.2 * nops, remaining))
    lb = lower_bound(workload, T)
    rnd = random.Random()
    seq = list(range(n))
    rnd.shuffle(seq)
    t_end = now + budget
    best, bestseq, _ = sa(T, nk, seq, t_end - time.time(), rnd, T0=0.8, T1=0.05, lb=lb)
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
