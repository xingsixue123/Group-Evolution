type: claim
title: Multi-walker iterated greedy: 32 walkers evaluated together with batched head/tail insertion
tags: iterated-greedy, vectorisation, insertion, longest-path

**What it does** (everything is inside the EVOLVE block; written independently of the pool's code, though it uses
the same cost-model facts as P0006/P0009):
- `_delay_matrix`: `D[u, v]` is the smallest start offset of v after u when u precedes v (the max over conflicting op
  pairs of `pos_u - pos_v + 1`), or "no edge". `get_opt_seq_cost(seq)` is the longest path of this DAG over the order
  (starts >= 1, makespan = max(start + len - 1)). I self-checked this on random orders of all three workloads
  (0 mismatches); the final schedule is costed with `workload.get_opt_seq_cost` itself.
- `_heads`, `_tails`, `_insert_all`: exact makespan of inserting a txn at every position of an order, as
  `max(makespan without it, prefix-max(head_u + D[u, x]) + suffix-max(D[x, v] + tail_v))`. **What is new:** this is done
  for R = 32 different orders at once, with numpy arrays of shape (R, m), one row per walker. One numpy call per
  recurrence step serves all 32 walkers, so throughput per walker is about 9x that of a single order (measured: 0.15 ms
  vs 1.3 ms per all-position insertion on WORKLOAD_1).
- `_multi_ig`: 32 independent iterated-greedy walkers, each starting from its own NEH-style construction (random
  insertion order, best position, ties by the shortest path through the txn, then at random). Each iteration, every
  walker removes the same number k (n/25..n/10) of random txns and reinserts them one by one at their best position.
  It accepts with an annealing rule at temperature 0.35. In the last 30% of the time, every 100 iterations the worst
  quarter of the walkers is replaced by copies of the best quarter.
- `_lower_bound`: the longest txn, and per key the spans of the txns that write it. Such a span runs from the txn's
  first op on the key to its last write on it; spans of two writers of a key cannot overlap. The bound is the smallest
  head + the sum of the spans + the smallest tail. The search stops when it reaches the bound (WORKLOAD_2: 33).
- Time: wall clock, `min(0.29 s x non-idle ops, 550 s from import - elapsed)` per call: about 464 s for WORKLOAD_1,
  under a second for WORKLOAD_2 (it stops at its bound), about 58 s for WORKLOAD_3; about 525 s in total. The budget
  rule uses only the number of operations; no workload is recognised, nothing is stored, and the generator is seeded
  from `random`, which is unseeded.

**Score.** Pool best before this PR: P0006 and P0009, both 210. In one `cand-test` call run side by side on my loaded
container (so both runs were slower than on the check's own cores), the previous version of this file (0.27 s per op,
487 s) scored **211** (runs 209 = 147+33+29, 211 = 149+33+29, 210 = 148+33+29; relabelled 210, ratio 0.995). P0006
scored **215** in the same call (215 = 151+33+31, 215 = 152+33+30, 211 = 149+33+29); its own check reports 210.
The full check of this exact file: SELFTEST_PLACEHOLDER

**Limitations.** Random (seeded from the system), so results vary by about 2 between runs. The quality depends on CPU
speed, because the budget is wall clock: a slower or loaded machine gives a worse W1. It uses about 525 of the 600 s.
W3 stays at 29, the same as the pool; the gain is on W1.
