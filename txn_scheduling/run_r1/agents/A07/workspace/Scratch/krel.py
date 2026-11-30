import sys, random, time, math, collections
sys.path.insert(0, '/app'); sys.path.insert(0, '/workspace/Cand/v2')
import initial_program as C
from txn_simulator import Workload
from workloads import WORKLOAD_1, WORKLOAD_3
def ig_rel(E, seq, cur, deadline, rng, kmin, kmax, temp, lb, keytx, prel):
    n = len(seq); best, bseq = cur, seq[:]
    keys = list(keytx)
    while best > lb and time.time() < deadline:
        k = rng.randint(kmin, kmax)
        if rng.random() < prel:
            kk = rng.choice(keys); txs = keytx[kk]
            out = rng.sample(txs, min(k, len(txs)))
            so = set(out); rest = [t for t in seq if t not in so]
        else:
            rem = set(rng.sample(range(n), k))
            rest = [t for i, t in enumerate(seq) if i not in rem]; out = [seq[i] for i in rem]
        rng.shuffle(out)
        s, P, q, Q = E.full(rest)
        for t in out:
            p, c = E.best_insert(rest, s, q, t, rng)
            rest.insert(p, t)
            for a in (s, P, q, Q): a.insert(p, 0)
            E.heads_from(rest, s, P, p); E.tails_to(rest, q, Q, p)
        if c <= cur or rng.random() < math.exp((cur - c) / temp):
            seq, cur = rest, c
            if c < best: best, bseq = c, seq[:]
    return best, bseq
W = {'1': WORKLOAD_1, '3': WORKLOAD_3}[sys.argv[1]]
budget, reps, seed, prel, kmin, kmax = float(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), float(sys.argv[5]), int(sys.argv[6]), int(sys.argv[7])
rng = random.Random(seed); w = Workload(W); D, L, lb = C._delay_matrix(w); E = C._Engine(D, L); n = 100
keytx = collections.defaultdict(list)
for i, t in enumerate(w.txns):
    for (o, k, p, _) in t: keytx[k].append(i)
keytx = {k: v for k, v in keytx.items() if len(v) > 1}
res = collections.Counter()
for _ in range(reps):
    end = time.time() + budget; best = None
    for r in range(6):
        seq, cur = C._construct(E, n, rng)
        c, s = ig_rel(E, seq, cur, min(end, time.time() + 0.5 * budget / 6), rng, kmin, kmax, 0.35, lb, keytx, prel)
        if best is None or c < best: best, bseq = c, s
    res[ig_rel(E, bseq, best, end, rng, kmin, kmax, 0.35, lb, keytx, prel)[0]] += 1
print(sys.argv[1:], sorted(res.items()))
