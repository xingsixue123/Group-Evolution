import sys, json, time, math, random
sys.path.insert(0, '/app'); sys.path.insert(0, '/workspace/Scratch/exp')
from lib import *
from lib import _lag_matrix, _heads_tails, _heads, _tails, _clique_bound
import numpy as _np
from txn_simulator import Workload
import workloads as W
args = dict(a.split('=') for a in sys.argv[1:])
wi = int(args.get('w', 1)) - 1; T = float(args.get('T', 200)); seed = int(args.get('seed', 1))
kmin = int(args.get('kmin', 3)); kmax = int(args.get('kmax', 10)); temp = float(args.get('temp', 0.3))
pseg = float(args.get('pseg', 0.4)); pcrit = float(args.get('pcrit', 0.3)); regret = int(args.get('regret', 0))
restart = float(args.get('restart', 0))  # if >0: every that many seconds without improvement, go back to best
tag = args.get('tag', '')
sec = float(args.get('sec', 0)); secw = int(args.get('secw', 0))
w = Workload([W.WORKLOAD_1, W.WORKLOAD_2, W.WORKLOAD_3][wi])
rng = random.Random(seed)
n = w.num_txns; A, L = _lag_matrix(w); Lm1 = L - 1
def profile(r, rh, rt, x):
    Mm = int((rh + rt).max())
    H = _np.empty(len(r) + 1, dtype=_np.int64); H[0] = 1
    H[1:] = _np.maximum(_np.maximum.accumulate(rh + A[r, x]), 1)
    Tt = _np.empty(len(r) + 1, dtype=_np.int64); Tt[-1] = Lm1[x]
    Tt[:-1] = _np.maximum(_np.maximum.accumulate((A[x, r] + rt)[::-1])[::-1], Lm1[x])
    thr = H + Tt
    return _np.maximum(Mm, thr), thr
def insert(r, rh, rt, x, p):
    r = _np.insert(r, p, x); AQ = A[_np.ix_(r, r)]
    rh = _np.insert(rh, p, 0); rt = _np.insert(rt, p, 0)
    _heads(AQ, rh, p); _tails(AQ, rt, Lm1[r], p)
    return r, rh, rt
def choose(val, thr):
    ok = _np.nonzero(val == val.min())[0]; tt = thr[ok]; ok = ok[tt == tt.min()]
    return int(ok[rng.randrange(len(ok))])
q = _np.array(rng.sample(range(n), n)); h, tl = _heads_tails(q, A, Lm1); M = int((h + tl).max())
F = M + sec * int(((h + tl) >= M - secw).sum())
best_M, best_q = M, q.copy(); t0 = time.time(); it = 0; hist = []; t_imp = t0
while time.time() - t0 < T:
    it += 1
    k = rng.randint(kmin, kmax); mode = rng.random()
    if mode < pseg:
        i = rng.randrange(n - k + 1); rem = list(range(i, i + k))
    elif mode < pseg + pcrit:
        crit = list(_np.nonzero(h + tl >= M - 1)[0]); rng.shuffle(crit); rem = crit[:k]
    else:
        rem = rng.sample(range(n), k)
    xs = [int(q[i]) for i in rem]; rng.shuffle(xs)
    r = _np.delete(q, rem); rh, rt = _heads_tails(r, A, Lm1)
    if regret:
        while xs:
            bestsel = None
            for x in xs:
                val, thr = profile(r, rh, rt, x)
                key2 = val * 1000 + thr
                srt = _np.partition(key2, 1)[:2] if len(key2) > 1 else _np.array([key2[0], key2[0]])
                reg = int(srt.max() - srt.min()) // 1000 * 1 + (int(srt.min()) // 1000) * 0
                sc = (int(_np.sort(val)[1] - val.min()), -int(val.min()))
                if bestsel is None or sc > bestsel[0]:
                    bestsel = (sc, x, choose(val, thr))
            _, x, p = bestsel; xs.remove(x); r, rh, rt = insert(r, rh, rt, x, p)
    else:
        for x in xs:
            val, thr = profile(r, rh, rt, x); p = choose(val, thr); r, rh, rt = insert(r, rh, rt, x, p)
    M2 = int((rh + rt).max())
    F2 = M2 + sec * int(((rh + rt) >= M2 - secw).sum())
    if F2 <= F or rng.random() < math.exp(-(F2 - F) / temp):
        q, h, tl, M, F = r, rh, rt, M2, F2
        if M < best_M:
            best_M, best_q = M, q.copy(); hist.append((round(time.time() - t0), M)); t_imp = time.time()
    if restart and time.time() - t_imp > restart:
        q = best_q.copy(); h, tl = _heads_tails(q, A, Lm1); M = best_M; t_imp = time.time()
json.dump([int(v) for v in best_q], open(args.get("out","/tmp/x.json"),"w"))
assert w.get_opt_seq_cost([int(v) for v in best_q]) == best_M
print('%s W%d seed %d: best %d iters %d' % (tag or ' '.join(sys.argv[1:]), wi + 1, seed, best_M, it), hist[-3:], flush=True)
