import random

from txn_simulator import Workload
from workloads import WORKLOAD_1, WORKLOAD_2, WORKLOAD_3

# EVOLVE-BLOCK-START
import math
import time

_BANK = [0.0]  # seconds left unused by earlier calls, passed on to later ones
_RATE = 0.22


def _compile(workload):
    """Ops on keys that can constrain anything (written by some txn, touched by >= 2 txns)."""
    touch = {}
    written = set()
    for i, txn in enumerate(workload.txns):
        for (t, k, p, l) in txn:
            touch.setdefault(k, set()).add(i)
            if t == "w":
                written.add(k)
    keyid = {}
    T = []
    for txn in workload.txns:
        L = txn[0][3] if txn else 0
        ops = []
        for (t, k, p, l) in txn:
            if k in written and len(touch[k]) > 1:
                if k not in keyid:
                    keyid[k] = len(keyid)
                ops.append((keyid[k], p - 1, t == "w"))
        T.append((L, tuple(ops)))
    return T, len(keyid)


def _lower_bound(T, nk):
    """max(longest txn, per key: 1 + (writers-1)*min writer-to-writer delay + shortest writer - 1)."""
    lb = max(L for L, _ in T)
    per = [[] for _ in range(nk)]
    for i, (L, ops) in enumerate(T):
        for k, p, w in ops:
            if w:
                per[k].append(i)
    for k in range(nk):
        ws = sorted(set(per[k]))
        if len(ws) < 2:
            continue
        acc = {i: [(p, w) for kk, p, w in T[i][1] if kk == k] for i in ws}
        dmin = None
        for a in ws:
            for b in ws:
                if a == b:
                    continue
                d = max(pa - pb + 1 for pa, wa in acc[a] for pb, wb in acc[b] if wa or wb)
                if dmin is None or d < dmin:
                    dmin = d
        if dmin is not None and dmin > 0:
            lb = max(lb, 1 + (len(ws) - 1) * dmin + min(T[i][0] for i in ws) - 1)
    return lb


def get_best_schedule(workload, num_seqs):
    t_start = time.perf_counter()
    rnd = random.Random()
    n = workload.num_txns
    T, nk = _compile(workload)
    nops = sum(len(o) for _, o in T)
    budget = _RATE * nops + _BANK[0]
    _BANK[0] = 0.0
    deadline = t_start + budget
    LB = _lower_bound(T, nk)
    CK = 8
    NEG = -(10 ** 9)
    lens = [L for L, _ in T]
    opsl = [o for _, o in T]
    lam = 0.01

    def full(seq, rec):
        lw = [NEG] * nk
        mx = [NEG] * nk
        M = 0
        S = 0
        for pos in range(n):
            if pos % CK == 0:
                rec.append((lw[:], mx[:], M, S))
            i = seq[pos]
            s = 1
            ops = opsl[i]
            for k, p, w in ops:
                if w:
                    v = mx[k] - p + 1
                else:
                    v = lw[k] - p + 1
                if v > s:
                    s = v
            for k, p, w in ops:
                t = s + p
                if w:
                    lw[k] = t
                if t > mx[k]:
                    mx[k] = t
            e = s + lens[i] - 1
            S += e
            if e > M:
                M = e
        return M, S

    def partial(seq, frm, ckpts, thr, rec):
        c = frm // CK
        lw0, mx0, M, S = ckpts[c]
        lw = lw0[:]
        mx = mx0[:]
        for pos in range(c * CK, n):
            if pos % CK == 0 and pos > c * CK:
                rec.append((lw[:], mx[:], M, S))
            i = seq[pos]
            s = 1
            ops = opsl[i]
            for k, p, w in ops:
                if w:
                    v = mx[k] - p + 1
                else:
                    v = lw[k] - p + 1
                if v > s:
                    s = v
            for k, p, w in ops:
                t = s + p
                if w:
                    lw[k] = t
                if t > mx[k]:
                    mx[k] = t
            e = s + lens[i] - 1
            S += e
            if e > M:
                M = e
                if M + lam * S > thr:
                    return None
        if M + lam * S > thr:
            return None
        return M, S

    def anneal(seq, t_end, T0, T1):
        ck = []
        M, S = full(seq, ck)
        f = M + lam * S
        best = M
        bseq = seq[:]
        t0 = time.perf_counter()
        span = max(1e-6, t_end - t0)
        temp = T0
        it = 0
        while True:
            if it % 64 == 0:
                now = time.perf_counter()
                if now >= t_end or best <= LB:
                    break
                temp = T0 * (T1 / T0) ** ((now - t0) / span)
            it += 1
            r = rnd.random()
            s2 = seq[:]
            if r < 0.6:
                i = rnd.randrange(n)
                j = rnd.randrange(n - 1)
                x = s2.pop(i)
                s2.insert(j, x)
                frm = i if i < j else j
            elif r < 0.85:
                i = rnd.randrange(n)
                j = rnd.randrange(n)
                if i == j:
                    continue
                s2[i], s2[j] = s2[j], s2[i]
                frm = i if i < j else j
            else:
                ln = rnd.randint(2, 6)
                i = rnd.randrange(n - ln + 1)
                blk = s2[i:i + ln]
                del s2[i:i + ln]
                j = rnd.randrange(len(s2) + 1)
                s2[j:j] = blk
                frm = i if i < j else j
            thr = f - temp * math.log(1.0 - rnd.random())
            rec = []
            res = partial(s2, frm, ck, thr, rec)
            if res is None:
                continue
            seq = s2
            c = frm // CK
            ck[c + 1:] = rec
            M, S = res
            f = M + lam * S
            if M < best:
                best = M
                bseq = seq[:]
        return best, bseq

    seq = list(range(n))
    rnd.shuffle(seq)
    best, bseq = full(seq, [])[0], seq[:]
    # annealing cycles: the first from a random order, later ones restart from the best order found
    ncyc = 4
    cyc = 0
    while True:
        now = time.perf_counter()
        if now >= deadline or best <= LB:
            break
        left = deadline - now
        t_end = now + left / max(1, ncyc - cyc)
        start = bseq[:] if cyc > 0 else seq
        T0 = 2.0 if cyc == 0 else 0.7
        b, s = anneal(start[:], t_end, T0, 0.05)
        if b < best:
            best, bseq = b, s
        cyc += 1
    _BANK[0] = max(0.0, deadline - time.perf_counter())
    return workload.get_opt_seq_cost(bseq), bseq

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
