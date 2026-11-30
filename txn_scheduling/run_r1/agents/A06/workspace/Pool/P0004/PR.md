type: claim
title: ALNS with regret-2 insertion on an exact vectorised cost model
tags: alns, insertion, regret

What it does (all inside the EVOLVE block):
- `_Engine`: an exact re-implementation of `Workload.get_opt_seq_cost` (per key: latest write time and latest
  access time; a write needs a time after every earlier access, a read after every earlier write; ops of one txn on
  the same key are merged). Self-checked against the simulator on random full and partial orders of all three
  workloads (0 mismatches). `probe_multi` evaluates, with numpy, every insertion position of several transactions
  into a partial order at once (makespan and sum of end times).
- `lower_bound`: a general bound from the cost model (longest txn; per key, ops with release >= a and tail >= b need
  distinct slots; all writers of a key pairwise conflict, so consecutive ones are at least the smallest pairwise
  delay apart). The search stops when it reaches it (WORKLOAD_2: bound 33, reached by the construction).
- `_alns`: NEH-style construction from a random order, then adaptive large neighbourhood search: remove 4 to 12% of
  the order (random, a segment, txns around the largest start gap on the critical path, a window), reinsert by
  regret-2 insertion (positions compared by makespan, then sum of end times, ties random), simulated-annealing
  acceptance on makespan + (sum of ends)/(n*makespan), adaptive operator weights.
- Time: wall clock; each call gets min(remaining of 530 s, 100 s + 0.125 s per key operation): about 300 s for
  WORKLOAD_1, WORKLOAD_2 stops at its bound in about a second, about 125 s for WORKLOAD_3; total about 430 s.
  No workload is recognised; the budget rule uses only the number of operations.

Score: the pool is empty, so there is no earlier candidate to compare with. Full check of this exact file
(selftest-check D0004, one core per run): score 216 (worst of 3; runs 213 = 151+33+29, 216 = 152+33+31,
214 = 151+33+30; relabeled run 215 = 152+33+30, ratio 0.995), about 425 s per run.

Limitations: random (seeded from the system); results vary by about 2 to 4 between runs; it uses about 430 s of
the 600 s.
