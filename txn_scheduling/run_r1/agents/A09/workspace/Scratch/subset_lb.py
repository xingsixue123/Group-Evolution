import sys, random, time
sys.path.insert(0, '/workspace/Scratch'); sys.path.insert(0, '/app')
from lb2 import hungarian  # noqa (prints lb2 output once)
import numpy as np
C = np.load('/workspace/Scratch/W1_weights.npy'); n = C.shape[0] - 1
def ap_lb(S):
    S = list(S); m = len(S)
    M = np.zeros((m+1, m+1)); M[:m, :m] = C[np.ix_(S, S)]; M[m, m] = 1e6
    return 16 + hungarian(M)[0]
S = list(range(n)); best = ap_lb(S); bestS = S[:]
t0 = time.time()
# greedy removal: drop node with smallest (min out + min in) within S, track best AP bound
while len(S) > 5:
    sub = C[np.ix_(S, S)].copy(); np.fill_diagonal(sub, 1e6)
    score = sub.min(1) + sub.min(0)
    S.pop(int(np.argmin(score)))
    b = ap_lb(S)
    if b > best: best, bestS = b, S[:]
print('greedy removal best AP-subset bound', best, 'size', len(bestS), time.time()-t0)
# local search: add/remove single nodes
random.seed(0)
S = set(bestS); cur = best
for it in range(1500):
    x = random.randrange(n)
    T = S ^ {x}
    if len(T) < 3: continue
    b = ap_lb(T)
    if b >= cur: S, cur = T, b
print('after local search', cur, 'size', len(S), sorted(S))
