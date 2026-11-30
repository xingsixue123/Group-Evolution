# SA with O(1) chain-lower-bound filter (valid when every pair of txns conflicts) + exact eval with abort
import sys, time, random, math, importlib.util
sys.path.insert(0, '/app')
from txn_simulator import Workload
from workloads import WORKLOAD_1, WORKLOAD_2, WORKLOAD_3

NEG = -(1 << 30)


def pair_d(E):
    info = [dict((k, (pw, pr, ua, uw)) for (k, pw, pr, ua, uw) in t) for t in E.txs]
    BIG = 1 << 20
    n = E.n
    D = [[NEG] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            if i == j:
                continue
            best = NEG
            for k, (pwi, pri, uai, uwi) in info[i].items():
                o = info[j].get(k)
                if o is None:
                    continue
                pwj, prj, uaj, uwj = o
                if uwi > -BIG:
                    best = max(best, uwi - min(pwj, prj) + 1)
                if pwj < BIG:
                    best = max(best, uai - pwj + 1)
            D[i][j] = best
    return D


class Evaluator:
    def __init__(self, E, step=8):
        self.E = E
        self.step = step

    def full(self, seq):
        """exact (ms, se) and checkpoints."""
        E = self.E
        W = [0] * E.nk; A = [0] * E.nk; ms = 0; se = 0
        cps = []
        for t, i in enumerate(seq):
            if t % self.step == 0:
                cps.append((W[:], A[:], ms, se))
            s = 1
            tt = E.ptx[i]
            for (k, cw, cr, ua, uw) in tt:
                v = A[k] + cw
                if v > s: s = v
                v = W[k] + cr
                if v > s: s = v
            for (k, cw, cr, ua, uw) in tt:
                v = s + ua
                if v > A[k]: A[k] = v
                v = s + uw
                if v > W[k]: W[k] = v
            e = s + E.lens[i] - 1
            se += e
            if e > ms: ms = e
        self.cps = cps
        return ms, se

    def from_pos(self, seq, p, limit):
        """exact (ms, se) of seq, using checkpoint <= p; returns (ms, None) early when ms > limit."""
        E = self.E
        c = p // self.step
        W0, A0, ms, se = self.cps[c]
        W = W0[:]; A = A0[:]
        ptx = E.ptx; lens = E.lens
        for t in range(c * self.step, len(seq)):
            i = seq[t]
            s = 1
            tt = ptx[i]
            for (k, cw, cr, ua, uw) in tt:
                v = A[k] + cw
                if v > s: s = v
                v = W[k] + cr
                if v > s: s = v
            for (k, cw, cr, ua, uw) in tt:
                v = s + ua
                if v > A[k]: A[k] = v
                v = s + uw
                if v > W[k]: W[k] = v
            e = s + lens[i] - 1
            se += e
            if e > ms:
                ms = e
                if ms > limit:
                    return ms, None
        return ms, se


def sa_chain(E, D, seq, budget, rng, clock=time.process_time, T0=1.0, T1=0.1, log=None, use_filter=True):
    n = E.n
    L = E.lens
    ev = Evaluator(E)
    ms, se = ev.full(seq)
    f = lambda m_, s_: m_ + s_ / (n * m_ + 1.0)
    cur = f(ms, se)
    best = ms; bseq = seq[:]
    chain = sum(D[seq[t]][seq[t + 1]] for t in range(n - 1)) + L[seq[-1]]
    t0 = clock(); it = 0; nf = 0; nfull = 0; acc = 0
    temp = T0
    while True:
        it += 1
        if it % 256 == 0:
            el = clock() - t0
            if el > budget: break
            temp = T0 * (T1 / T0) ** (el / budget)
        thr = cur - temp * math.log(1.0 - rng.random())
        mv = rng.random()
        # block relocate of length bl from a to insertion point b (in the remaining list)
        bl = 1 if mv < 0.6 else rng.randint(2, 6)
        a = rng.randrange(n - bl + 1)
        b = rng.randrange(n - bl + 1)
        if b == a: continue
        # chain delta
        x0 = seq[a]; x1 = seq[a + bl - 1]
        pa = seq[a - 1] if a > 0 else -1
        na = seq[a + bl] if a + bl < n else -1
        rest_len = n - bl
        # remaining list R = seq without block; insertion before R[b] (b in 0..rest_len)
        def R(i):
            return seq[i] if i < a else seq[i + bl]
        d = 0
        # removal
        if pa >= 0: d -= D[pa][x0]
        if na >= 0: d -= D[x1][na]
        else: d -= L[x1]
        if pa >= 0 and na >= 0: d += D[pa][na]
        elif na < 0 and pa >= 0: d += L[pa]
        # insertion between R(b-1) and R(b)
        pb = R(b - 1) if b > 0 else -1
        nb = R(b) if b < rest_len else -1
        if pb >= 0 and nb >= 0: d -= D[pb][nb]
        elif nb < 0 and pb >= 0: d -= L[pb]
        if pb >= 0: d += D[pb][x0]
        if nb >= 0: d += D[x1][nb]
        else: d += L[x1]
        newchain = chain + d
        if use_filter and newchain > thr:
            nf += 1
            continue
        blk = seq[a:a + bl]
        del seq[a:a + bl]
        seq[b:b] = blk
        nfull += 1
        p = min(a, b)
        m2, s2 = ev.from_pos(seq, p, thr)
        if s2 is not None and f(m2, s2) <= thr:
            acc += 1
            cur = f(m2, s2); chain = newchain
            ev.full(seq)  # refresh checkpoints (could be partial)
            if m2 < best:
                best = m2; bseq = seq[:]
                if log is not None: log.append((round(clock() - t0, 1), best))
        else:
            del seq[b:b + bl]
            seq[a:a] = blk
    return best, bseq, (it, nf, nfull, acc)


if __name__ == '__main__':
    spec = importlib.util.spec_from_file_location('cand', '/workspace/Cands/block_v4.py')
    ip = importlib.util.module_from_spec(spec); spec.loader.exec_module(ip)
    W = {'1': WORKLOAD_1, '2': WORKLOAD_2, '3': WORKLOAD_3}[sys.argv[1]]
    wl = Workload(W); E = ip._Engine(wl)
    D = pair_d(E)
    rng = random.Random(int(sys.argv[3]))
    seq = list(range(E.n)); rng.shuffle(seq)
    log = []
    b, s, st = sa_chain(E, D, seq, float(sys.argv[2]), rng, log=log, use_filter=(sys.argv[4] == '1') if len(sys.argv) > 4 else True)
    print('best', b, wl.get_opt_seq_cost(s), st, log)
