import sys, random, time, math, collections
sys.path.insert(0, '/app'); sys.path.insert(0, '/workspace/Cand/v2')
import initial_program as C
from txn_simulator import Workload
from workloads import WORKLOAD_1, WORKLOAD_3
def v2sched(E, n, rng, budget, lb, kmin, kmax):
    end = time.time() + budget; best = None
    for r in range(6):
        seq, cur = C._construct(E, n, rng)
        c, s = C._iterated_greedy(E, seq, cur, min(end, time.time() + 0.5 * budget / 6), rng, kmin, kmax, 0.35, lb)
        if best is None or c < best: best, bseq = c, s
    return C._iterated_greedy(E, bseq, best, end, rng, kmin, kmax, 0.35, lb)[0]
def shsched(E, n, rng, budget, lb, kmin, kmax, n0):
    end = time.time() + budget
    pop = []
    for _ in range(n0):
        seq, cur = C._construct(E, n, rng); pop.append((cur, seq))
    rounds = int(math.log2(n0)) + 1
    for r in range(rounds):
        left = end - time.time(); per = left / (rounds - r) / len(pop)
        new = []
        for c, s in pop:
            new.append(C._iterated_greedy(E, s, c, time.time() + per, rng, kmin, kmax, 0.35, lb))
        new.sort(key=lambda x: (x[0], rng.random()))
        pop = new[:max(1, len(new) // 2)]
    return pop[0][0]
W = {'1': WORKLOAD_1, '3': WORKLOAD_3}[sys.argv[1]]
mode, budget, reps, seed = sys.argv[2], float(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5])
rng = random.Random(seed); w = Workload(W); D, L, lb = C._delay_matrix(w); E = C._Engine(D, L); n = 100
kmin, kmax = 4, 10
res = collections.Counter()
for _ in range(reps):
    if mode == 'v2': res[v2sched(E, n, rng, budget, lb, kmin, kmax)] += 1
    else: res[shsched(E, n, rng, budget, lb, kmin, kmax, int(mode[2:]))] += 1
print(sys.argv[1:], sorted(res.items()))
