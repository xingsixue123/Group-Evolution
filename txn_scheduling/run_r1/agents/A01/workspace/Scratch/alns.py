import sys, random, time, math
sys.path.insert(0, '/app')
import numpy as np
from txn_simulator import Workload
from workloads import WORKLOAD_1, WORKLOAD_2, WORKLOAD_3
from engine import Engine, probe_insert, cost2, probe_multi
REP = 'mix'
FOBJ = 'se'
QLO, QHI = 4, 12
SEC = True


def critical_txns(E, seq):
    nk = E.nk
    W = [(0, -1)] * nk
    A = [(0, -1)] * nk
    S = {}
    par = {}
    for i in seq:
        s = 1; who = -1
        for (k, cw, cr, ua, uw) in E.ptx[i]:
            v = A[k][0] + cw
            if v > s: s = v; who = A[k][1]
            v = W[k][0] + cr
            if v > s: s = v; who = W[k][1]
        S[i] = s; par[i] = who
        for (k, cw, cr, ua, uw) in E.ptx[i]:
            v = s + ua
            if v > A[k][0]: A[k] = (v, i)
            v = s + uw
            if v > W[k][0]: W[k] = (v, i)
    last = max(seq, key=lambda i: S[i] + E.lens[i])
    path = []
    x = last
    while x != -1:
        path.append(x); x = par[x]
    path.reverse()
    return path, S


def repair_regret(E, P, R, rng):
    R = R[:]
    n = E.n
    while R:
        if len(R) == 1:
            return repair(E, P, R, rng)
        ms, se = probe_multi(E, P, R)
        M = n * (max(E.lens) + int(ms.max())) + 1
        key = ms * M + se
        srt = np.sort(ms, axis=1)
        reg = srt[:, 1] - srt[:, 0]
        bestk = key.min(1)
        # max regret, then smallest best key, random tie
        cand = [a for a in range(len(R)) if reg[a] == reg.max()]
        mk = min(bestk[a] for a in cand)
        cand = [a for a in cand if bestk[a] == mk]
        a = cand[rng.randrange(len(cand))]
        pos = np.flatnonzero(key[a] == mk)
        P.insert(int(pos[rng.randrange(len(pos))]), R[a])
        R.pop(a)
    return P


def repair(E, P, R, rng):
    rng.shuffle(R)
    for x in R:
        ms, se = probe_insert(E, P, x)
        if SEC:
            ms = ms * 100000 + se
        mn = ms.min()
        cands = np.flatnonzero(ms == mn)
        r = int(cands[rng.randrange(len(cands))])
        P.insert(r, x)
    return P


def alns(E, secs, seed=0, init=None, log=False):
    rng = random.Random(seed)
    n = E.n
    t0 = time.process_time()
    if init is None:
        order = list(range(n)); rng.shuffle(order)
        seq = repair(E, [order[0]], order[1:], rng)
    else:
        seq = init[:]
    def f(sq):
        if not SEC: return E.cost(sq)
        if FOBJ == 'se':
            m_, s_ = cost2(E, sq)
            return m_ + s_ / (n * m_)
        S, par = critical_txns(E, sq)[1], None
        ends = [S[i] + E.lens[i] - 1 for i in sq]
        m_ = max(ends)
        c = sum(1 for e in ends if e == m_)
        c2 = sum(1 for e in ends if e == m_ - 1)
        if FOBJ == 'cnt':
            return m_ + 0.5 * c / (n + 1) + 0.5 * c2 / (n + 1) ** 2
        return m_ + 0.5 * c / (n + 1) + 0.4 * sum(ends) / (n * m_ * (n + 1))
    cur = f(seq); best = int(cur); bseq = seq[:]
    if log: print('init', cur, time.process_time() - t0, flush=True)
    it = 0
    T0, T1 = 1.5, 0.2
    ops = ['rand', 'seg', 'crit', 'rel']
    wts = [1.0] * 4
    while True:
        el = time.process_time() - t0
        if el > secs: break
        it += 1
        temp = T0 * (T1 / T0) ** (el / secs)
        q = rng.randint(QLO, QHI)
        o = rng.choices(range(4), weights=wts)[0]
        if o == 0:
            idx = set(rng.sample(range(n), q))
        elif o == 1:
            a = rng.randrange(n - q + 1); idx = set(range(a, a + q))
        elif o == 2:
            path, S = critical_txns(E, seq)
            pos = {t: i for i, t in enumerate(seq)}
            # around the largest start gap on the critical path
            gaps = [(S[path[j + 1]] - S[path[j]], j) for j in range(len(path) - 1)]
            if gaps:
                gaps.sort(reverse=True)
                j = gaps[min(len(gaps) - 1, int(rng.expovariate(1.0) * 1.5))][1]
                lo = max(0, j - q // 2); cand = path[lo:lo + q]
                idx = set(pos[t] for t in cand)
            else:
                idx = set(rng.sample(range(n), q))
        else:
            # related: txns near a random seed in the order window
            a = rng.randrange(n)
            win = list(range(max(0, a - 2 * q), min(n, a + 2 * q)))
            idx = set(rng.sample(win, min(q, len(win))))
        R = [seq[i] for i in idx]
        P = [seq[i] for i in range(n) if i not in idx]
        ro = (rng.random() < 0.5) if REP == 'mix' else (REP == 'regret')
        new = (repair_regret if ro else repair)(E, P, R, rng)
        c = f(new)
        if c < cur or (c == cur) or rng.random() < math.exp((cur - c) / temp):
            seq = new; cur = c
            if int(c) < best:
                best = int(c); bseq = new[:]
                wts[o] += 0.5
                if log: print(it, 'best', best, ops[o], 'regret' if ro else 'greedy', '%.1f' % el, flush=True)
    return best, bseq, it


if __name__ == '__main__':
    W = {'1': WORKLOAD_1, '2': WORKLOAD_2, '3': WORKLOAD_3}[sys.argv[1]]
    wl = Workload(W); E = Engine(wl)
    SEC = bool(int(sys.argv[4])) if len(sys.argv) > 4 else True
    REP = sys.argv[5] if len(sys.argv) > 5 else 'mix'
    FOBJ = sys.argv[6] if len(sys.argv) > 6 else 'se'
    if len(sys.argv) > 8: QLO, QHI = int(sys.argv[7]), int(sys.argv[8])
    b, s, it = alns(E, float(sys.argv[2]), int(sys.argv[3]), log=True)
    print('best', b, 'iters', it, 'check', wl.get_opt_seq_cost(s))
    print(s)
