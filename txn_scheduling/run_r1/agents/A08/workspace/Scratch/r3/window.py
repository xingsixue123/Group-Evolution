import numpy as np
from lagmodel import heads_tails, NEG

def window_opt(q, p, k, A, Lm1, cur_M):
    """Exactly optimise the order of q[p:p+k] in place (others fixed). Returns (M, new_q) best found (M<=cur_M)."""
    n = len(q)
    win = q[p:p + k]
    rest = np.concatenate([q[:p], q[p + k:]])
    h, tl = heads_tails(rest, A, Lm1)
    Mr = int((h + tl).max()) if len(rest) else 0
    before = rest[:p]; after = rest[p:]
    if p > 0:
        H = np.maximum((h[:p, None] + A[np.ix_(before, win)]).max(0), 1)
    else:
        H = np.ones(k, dtype=np.int64)
    if len(after):
        T = np.maximum((A[np.ix_(win, after)] + tl[p:][None, :]).max(1), Lm1[win])
    else:
        T = Lm1[win].copy()
    H = H.tolist(); T = T.tolist()
    D = A[np.ix_(win, win)].tolist()
    best = [cur_M + 1, None]   # look for <= cur_M ... we want min
    lbs = [H[i] + T[i] for i in range(k)]
    base = max(Mr, max(lbs))
    if base >= cur_M:
        return cur_M, None, Mr
    order = []
    Pv = [0] * k
    used = [False] * k
    target = [cur_M]  # best value so far (strict improvement wanted below it)
    res = [None]
    def dfs(depth, curmax):
        if depth == k:
            if curmax < target[0]:
                target[0] = curmax; res[0] = order[:]
            return
        # bound with unplaced nodes' own H+T
        for c in range(k):
            if used[c]: continue
            pc = H[c]
            for a in order:
                v = Pv[a] + D[a][c]
                if v > pc: pc = v
            m = pc + T[c]
            if m < curmax: m = curmax
            if m >= target[0]: continue
            used[c] = True; order.append(c); Pv[c] = pc
            dfs(depth + 1, m)
            order.pop(); used[c] = False
            if target[0] <= base: return
    dfs(0, Mr)
    if res[0] is None:
        return cur_M, None, Mr
    newq = q.copy(); newq[p:p + k] = win[res[0]]
    return target[0], newq, Mr
