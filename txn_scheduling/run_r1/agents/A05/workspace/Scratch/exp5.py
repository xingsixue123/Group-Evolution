import sys, random, time
sys.path.insert(0, '/app'); sys.path.insert(0, '/workspace/Scratch')
import numpy as np
from txn_simulator import Workload
import workloads as Wk
from block import block_matrix, apply_block
exec(open('/workspace/Scratch/c2/block.py').read().split('def get_best_schedule')[0])
def run(W, L, n, secs, rng, variant):
    order = list(range(n)); rng.shuffle(order); seq = [order[0]]
    for t in order[1:]:
        ic = _insertion_costs(seq, t, W, L); ps = np.flatnonzero(ic == ic.min()); seq.insert(int(ps[rng.randrange(len(ps))]), t)
    cur = _cost(seq, W, L); best, bseq = cur, seq[:]
    masks = {}
    for b in (1, 2, 3):
        nr = n - b + 1; M = np.zeros((nr, n + 1), dtype=bool)
        for r in range(nr): M[r, r:r + b + 1] = True
        masks[b] = M
    tu = np.zeros(n, dtype=np.int64); since = 0; it = 0; t0 = time.time()
    while time.time() - t0 < secs:
        it += 1
        if variant == 'reloc': bs = [1]
        elif variant == 'rand': bs = [rng.choices((1, 2, 3), (0.5, 0.3, 0.2))[0]]
        else: bs = [1, 2, 3]
        sa = np.asarray(seq); opts = []
        for b in bs:
            C = block_matrix(seq, W, L, b); C[masks[b]] = 10**9
            if C.min() >= best:
                tb = tu[sa] > it
                blocked = np.zeros(n - b + 1, dtype=bool)
                for j in range(b): blocked |= tb[j:j + n - b + 1]
                C[blocked, :] = 10**9
            opts.append((C.min(), b, C))
        m = min(o[0] for o in opts)
        choices = [(b, C) for (mm, b, C) in opts if mm == m]
        b, C = choices[rng.randrange(len(choices))]
        cand = np.argwhere(C == m); r, g = (int(x) for x in cand[rng.randrange(len(cand))])
        moved = seq[r:r + b]; seq = apply_block(seq, r, b, g)
        for t in moved: tu[t] = it + 8 + rng.randrange(9)
        cur = int(m); since += 1
        if cur < best: best, bseq, since = cur, seq[:], 0
        if since > 1000:
            seq = bseq[:]; a = rng.randrange(n-8); seg = seq[a:a+8]; rng.shuffle(seg); seq[a:a+8] = seg; since = 0
    return best, it
name, variant, seed, secs = sys.argv[1], sys.argv[2], int(sys.argv[3]), float(sys.argv[4])
wl = Workload(getattr(Wk, name)); n = wl.num_txns; W, L, acc = _build(wl)
b, it = run(W, L, n, secs, random.Random(seed), variant)
print(name, variant, seed, 'best', b, 'steps', it, flush=True)
