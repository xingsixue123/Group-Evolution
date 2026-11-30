import sys, collections
sys.path.insert(0, '/app'); sys.path.insert(0, '/workspace/Scratch')
from txn_simulator import Workload
import workloads as W
for name in ['WORKLOAD_1','WORKLOAD_2','WORKLOAD_3']:
    wl = Workload(getattr(W, name))
    n = wl.num_txns
    Ls = collections.Counter(wl.txns[t][0][3] for t in range(n))
    kw = collections.Counter(); kr = collections.Counter(); multi = 0
    pos = collections.defaultdict(list)
    for t in range(n):
        ks = collections.Counter(k for (_, k, _, _) in wl.txns[t])
        if any(c > 1 for c in ks.values()): multi += 1
        for (ty, k, p, _) in wl.txns[t]:
            (kw if ty == 'w' else kr)[k] += 1
            pos[k].append((ty, p))
    print(name, 'lens', dict(Ls), 'txns with repeated key', multi, 'keys', len(set(kw) | set(kr)))
    hot = sorted(set(kw) | set(kr), key=lambda k: -(kw[k] + kr[k]))[:12]
    for k in hot:
        wp = collections.Counter(p for ty, p in pos[k] if ty == 'w')
        rp = collections.Counter(p for ty, p in pos[k] if ty == 'r')
        print(f'  key {k}: w={kw[k]} r={kr[k]} wpos={sorted(wp.items())} rpos={sorted(rp.items())}')
    tot_w = sum(kw.values())
    print('  keys with >=2 writers:', sum(1 for k in kw if kw[k] >= 2))
