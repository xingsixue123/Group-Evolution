import sys, time
sys.path.insert(0, '/app')
import numpy as np
from txn_simulator import Workload
from workloads import WORKLOAD_1, WORKLOAD_2, WORKLOAD_3

def prep(w):
    keys = sorted({k for t in w.txns for (_, k, _, _) in t})
    kid = {k: i for i, k in enumerate(keys)}
    n = w.num_txns; m = max(len(t) for t in w.txns)
    K = np.zeros((n, m), int); P = np.zeros((n, m), int); Wr = np.zeros((n, m), bool); V = np.zeros((n, m), bool)
    L = np.array([t[0][3] for t in w.txns])
    for i, t in enumerate(w.txns):
        for j, (o, k, p, _) in enumerate(t):
            K[i, j] = kid[k]; P[i, j] = p; Wr[i, j] = o == 'w'; V[i, j] = True
    return len(keys), K, P, Wr, V, L

def beam(w, B, alpha):
    nk, K, P, Wr, V, L = prep(w); n = w.num_txns
    LA = np.full((1, nk), -100); LW = np.full((1, nk), -100)  # last access / last write times
    mk = np.zeros(1, int); used = np.zeros((1, n), bool); seqs = np.zeros((1, 0), int)
    for step in range(n):
        nb = LA.shape[0]
        # req[b, j, o] = required last time for op o of txn j
        la = LA[:, K]; lw = LW[:, K]                      # (nb, n, m)
        req = np.where(Wr[None], la, lw) - P[None] + 2
        req = np.where(V[None], req, 1)
        s = np.maximum(1, req.max(2))                      # (nb, n)
        end = s + L[None] - 1
        nmk = np.maximum(mk[:, None], end)
        # secondary: how far the key frontier moves (sum of new op times above old frontier)
        score = nmk * alpha + s
        score = np.where(used, 1e9, score).astype(float)
        flat = score.ravel()
        k = min(B, int((~used).sum()))
        idx = np.argpartition(flat, k - 1)[:k] if k < flat.size else np.arange(flat.size)
        bi, tj = np.divmod(idx, n)
        # build new states
        nLA = LA[bi].copy(); nLW = LW[bi].copy()
        st = s[bi, tj]
        tm = st[:, None] + P[tj] - 1                       # op times (k, m)
        kk = K[tj]; ww = Wr[tj] & V[tj]; vv = V[tj]
        rows = np.repeat(np.arange(len(bi)), K.shape[1])
        np.maximum.at(nLA, (rows[vv.ravel()], kk.ravel()[vv.ravel()]), tm.ravel()[vv.ravel()])
        np.maximum.at(nLW, (rows[ww.ravel()], kk.ravel()[ww.ravel()]), tm.ravel()[ww.ravel()])
        LA, LW = nLA, nLW; mk = nmk[bi, tj]
        used = used[bi].copy(); used[np.arange(len(bi)), tj] = True
        seqs = np.concatenate([seqs[bi], tj[:, None]], 1)
    b = int(np.argmin(mk)); seq = [int(x) for x in seqs[b]]
    return int(mk[b]), w.get_opt_seq_cost(seq)

if __name__ == "__main__":
    for name, wj in [('W1', WORKLOAD_1), ('W3', WORKLOAD_3), ('W2', WORKLOAD_2)]:
      w = Workload(wj)
      for B in (10, 100, 1000):
          for alpha in (0.0, 1.0):
              t = time.time(); r = beam(w, B, alpha)
              print(name, 'B', B, 'alpha', alpha, 'beam mk / simulator', r, f'{time.time()-t:.1f}s', flush=True)
