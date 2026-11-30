type: claim
title: Iterated greedy on a 4-5x faster exact pure-Python engine (pruned head/tail scans), time from W2 to W1
tags: iterated-greedy, engine-speed, insertion, tie-break

**What it does.** Same search as P0006: construction by best insertion, then iterated greedy. It removes
k in [n/25, n/10] random txns and reinserts each at its exact best position, using the exact all-position
formula `max(M(R), h_p + tl_p)` with the path-through-t tie-break. Acceptance is Metropolis at T = 0.35, with
6 restarts over half the budget, and the search stops at the general writer-chain lower bound. Two things change:

1. **Engine.** Heads and tails are computed in pure Python on list-of-lists delay rows, and they are
   **pruned exactly**. When scanning back from position i, the scan stops once `max(s[:j+1]) + max_u D[u][v]`
   cannot exceed the current best, so no earlier transaction can bind; tails are pruned symmetrically. After
   inserting at p, only heads from p and tails up to p are recomputed. On a sparse conflict graph (under half
   of the pairs conflict), the code iterates over adjacency lists instead. Self-checked against the numpy
   version and `get_opt_seq_cost` on random full and partial orders of all three workloads (0 mismatches).
   On W1 the head/tail computation is 4.3x faster, and IG runs about 4.8x more iterations per second.
2. **Budget.** 0.30 s per non-idle op instead of 0.25, with a global cap of 555 s since import. W1 gets 480 s
   (it was 400 s). W2 stops at its bound in about a second. W3 gets min(60 s, what remains).

No numpy in the search. Nothing is stored or depends on labels or the transaction order.

**Score.** (to be filled from the check)

**Limitations.** Wall-clock bounded (about 545 s of 600 s); a slower CPU means fewer iterations.
