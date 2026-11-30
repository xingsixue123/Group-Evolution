import sys, random, time, math
sys.path.insert(0, '/app'); sys.path.insert(0, '/workspace/Cand/v1')
import initial_program as C
from txn_simulator import Workload
from workloads import WORKLOAD_1, WORKLOAD_2, WORKLOAD_3
def ox(a, b, rng):
    n = len(a); i, j = sorted(rng.sample(range(n + 1), 2))
    seg = a[i:j]; ss = set(seg); rest = [x for x in b if x not in ss]
    return rest[:i] + seg + rest[i:]
if __name__ == '__main__':
    W = {'1': WORKLOAD_1, '2': WORKLOAD_2, '3': WORKLOAD_3}[sys.argv[1]]
    secs, seed, P, tinit, tchild = float(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), float(sys.argv[5]), float(sys.argv[6])
    rng = random.Random(seed); w = Workload(W); D, L, lb = C._delay_matrix(w); n = w.num_txns
    t0 = time.time(); end = t0 + secs; T = 0.35
    pop = []
    for _ in range(P):
        s = C._construct(D, L, n, rng); c = C._makespan(D, L, s)
        c, s = C._iterated_greedy(D, L, s, c, time.time() + tinit, rng, 4, 10, T, lb)
        pop.append((c, s))
    print('init', sorted(c for c, _ in pop), round(time.time() - t0))
    wins = 0; tries = 0
    while time.time() < end:
        (ca, a), (cb, b) = rng.sample(pop, 2)
        ch = ox(a, b, rng); cc = C._makespan(D, L, ch)
        cc, ch = C._iterated_greedy(D, L, ch, cc, time.time() + tchild, rng, 4, 10, T, lb)
        tries += 1
        if cc < min(ca, cb): wins += 1
        pop.sort(key=lambda x: x[0])
        if cc <= pop[-1][0] and all(ch != s for _, s in pop):
            pop[-1] = (cc, ch)
    print(sys.argv[1:], 'final', sorted(c for c, _ in pop), 'wins', wins, '/', tries)
