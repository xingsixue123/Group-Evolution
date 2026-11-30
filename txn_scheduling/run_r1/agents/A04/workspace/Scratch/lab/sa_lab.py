import sys, math, random, time
sys.path.insert(0, '/app'); sys.path.insert(0, '/workspace/Scratch/c1')
import initial_program as P
from txn_simulator import Workload
from workloads import WORKLOAD_1, WORKLOAD_2, WORKLOAD_3

class Inc:
    """Order + per-position snapshots of (lastA, lastW, ms) so that a move is re-simulated only from its first changed position."""
    def __init__(self, txns, nk, seq):
        self.txns, self.nk = txns, nk
        self.set(seq)
    def set(self, seq, lo=0):
        if lo == 0:
            self.seq = seq[:]
            self.snA = [None] * (len(seq) + 1); self.snW = [None] * (len(seq) + 1); self.snM = [0] * (len(seq) + 1)
            A = [-1] * self.nk; W = [-1] * self.nk; ms = 0
        else:
            self.seq = seq
            A = self.snA[lo][:]; W = self.snW[lo][:]; ms = self.snM[lo]
        txns = self.txns
        n = len(seq)
        for pos in range(lo, n):
            self.snA[pos] = A[:]; self.snW[pos] = W[:]; self.snM[pos] = ms
            rd, wr, L = txns[seq[pos]]
            s = 0
            for k, p in rd:
                v = W[k] - p
                if v >= s: s = v + 1
            for k, p in wr:
                v = A[k] - p
                if v >= s: s = v + 1
            for k, p in rd:
                t = s + p
                if t > A[k]: A[k] = t
            for k, p in wr:
                t = s + p
                if t > A[k]: A[k] = t
                if t > W[k]: W[k] = t
            if s + L > ms: ms = s + L
        self.snA[n] = A; self.snW[n] = W; self.snM[n] = ms
        self.cost = ms
        return ms
    def eval_from(self, seq, lo, cap=None):
        A = self.snA[lo][:]; W = self.snW[lo][:]; ms = self.snM[lo]
        txns = self.txns
        for pos in range(lo, len(seq)):
            rd, wr, L = txns[seq[pos]]
            s = 0
            for k, p in rd:
                v = W[k] - p
                if v >= s: s = v + 1
            for k, p in wr:
                v = A[k] - p
                if v >= s: s = v + 1
            for k, p in rd:
                t = s + p
                if t > A[k]: A[k] = t
            for k, p in wr:
                t = s + p
                if t > A[k]: A[k] = t
                if t > W[k]: W[k] = t
            if s + L > ms:
                ms = s + L
                if cap is not None and ms > cap: return ms
        return ms

def load(w):
    wl = Workload({'1': WORKLOAD_1, '2': WORKLOAD_2, '3': WORKLOAD_3}[w])
    txns, nk = P._compile(wl)
    return wl, txns, nk, P._make_cost(txns, nk)

def sa(txns, nk, seq, evals, t_hi, t_lo, rng, moves=('ins',), cap_abort=True):
    inc = Inc(txns, nk, seq); n = len(seq)
    cur = inc.cost; best = cur; bestseq = seq[:]
    temp = t_hi
    for it in range(evals):
        if it & 255 == 0:
            temp = t_hi * (t_lo / t_hi) ** (it / evals)
        mv = moves[rng.randrange(len(moves))]
        s2 = inc.seq[:]
        if mv == 'ins':
            i = rng.randrange(n); j = rng.randrange(n - 1)
            if j >= i: j += 1
            x = s2.pop(i); s2.insert(j, x); lo = min(i, j)
        elif mv == 'swap':
            i = rng.randrange(n); j = rng.randrange(n - 1)
            if j >= i: j += 1
            s2[i], s2[j] = s2[j], s2[i]; lo = min(i, j)
        elif mv == 'block':
            b = rng.randint(2, 5); i = rng.randrange(n - b + 1); blk = s2[i:i + b]; del s2[i:i + b]
            j = rng.randrange(n - b + 1); s2[j:j] = blk; lo = min(i, j)
        elif mv == 'near':
            i = rng.randrange(n); j = min(n - 1, max(0, i + rng.randint(-6, 6)))
            x = s2.pop(i); s2.insert(j, x); lo = min(i, j)
        # threshold: accept iff c2 <= cur - temp*ln(u)
        u = rng.random()
        thr = cur - temp * math.log(u) if u > 0 else 1e9
        c2 = inc.eval_from(s2, lo, cap=thr if cap_abort else None)
        if c2 <= thr:
            inc.set(s2, lo); cur = inc.cost
            if cur < best: best = cur; bestseq = inc.seq[:]
    return best, bestseq

if __name__ == '__main__':
    w = sys.argv[1]; evals = int(sys.argv[2]); seed = int(sys.argv[3]); moves = tuple(sys.argv[4].split(','))
    t_hi = float(sys.argv[5]) if len(sys.argv) > 5 else 2.0
    wl, txns, nk, cost = load(w)
    rng = random.Random(seed); seq = list(range(len(txns))); rng.shuffle(seq)
    t0 = time.time()
    b, s = sa(txns, nk, seq, evals, t_hi, 0.02, rng, moves)
    print(f'W{w} evals={evals} seed={seed} moves={moves} thi={t_hi} best={b} check={wl.get_opt_seq_cost(s)} secs={time.time()-t0:.1f}', flush=True)
