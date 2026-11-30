import sys; sys.path.insert(0,'/workspace/Scratch')
from model import *
for wi, W in enumerate(WLS):
    w = Workload(W); L, lag = build(w)
    bad = 0
    for t in range(300):
        seq = list(range(w.num_txns)); random.shuffle(seq)
        a = w.get_opt_seq_cost(seq); b = asap(seq, L, lag)
        if a != b: bad += 1
    print(wi+1, 'mismatches', bad)
