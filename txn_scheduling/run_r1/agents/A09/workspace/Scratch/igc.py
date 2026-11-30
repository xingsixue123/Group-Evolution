import sys, random, time, math, pickle
sys.path.insert(0, '/workspace/Scratch'); sys.path.insert(0, '/app')
import numpy as np
from ht import HT, delay_matrix

def evalc(h, seq):
    s = h.heads(seq); tl = h.tails(seq); v = s + tl; M = int(v.max())
    return M, int((v == M).sum()), int((v >= M - 1).sum())

def ig_crit(h, seq, tlimit, rng, d=4, T=0.5, Tc=1.0, mode=1, lb=0):
    cur = list(seq); cM, cK, cK2 = evalc(h, cur); best, bc = cur[:], cM
    t0 = time.time(); it = 0
    while time.time() - t0 < tlimit and bc > lb:
        it += 1; s = cur[:]
        rem = rng.sample(s, d)
        for x in rem: s.remove(x)
        for x in rem:
            ic = h.insert_costs(s, x); c = int(ic.min()); pos = np.flatnonzero(ic == c)
            s.insert(int(pos[rng.randrange(len(pos))]), x)
        M, K, K2 = evalc(h, s)
        k_new = K if mode == 1 else K + K2 / 1000.0
        k_cur = cK if mode == 1 else cK + cK2 / 1000.0
        if M < cM: acc = True
        elif M == cM: acc = k_new <= k_cur or rng.random() < math.exp(-(k_new - k_cur) / Tc)
        else: acc = rng.random() < math.exp(-(M - cM) / T)
        if acc:
            cur, cM, cK, cK2 = s, M, K, K2
            if M < bc: best, bc = s[:], M
    return bc, best, it

if __name__ == '__main__':
    from txn_simulator import Workload
    from workloads import *
    from igw import ig_ht
    w = Workload(WORKLOAD_1); D, L = delay_matrix(w); h = HT(D, L)
    sd = int(sys.argv[1]); tl = float(sys.argv[2]); mode = int(sys.argv[3]); Tc = float(sys.argv[4])
    rng = random.Random(sd); seq = list(range(100)); rng.shuffle(seq)
    if mode == 0: bc, best, it = ig_ht(h, seq, tl, rng)
    else: bc, best, it = ig_crit(h, seq, tl, rng, Tc=Tc, mode=mode)
    print('mode', mode, 'Tc', Tc, 'seed', sd, 'best', bc, 'iters', it, 'check', w.get_opt_seq_cost(best), flush=True)
    pickle.dump(best, open(f'igc_{mode}_{sd}.pkl', 'wb'))
