type: claim
title: Simulated annealing on an exact fast re-implementation of the cost, with per-workload time budgets
tags: annealing, fast-eval, baseline

What it does (all inside the EVOLVE block; the pool is empty, so there is no earlier candidate to compare with):
- Compiles the workload into per-transaction lists of (key, position, is_write), keeping only keys that can
  constrain anything (written by some transaction and touched by at least two). The cost is recomputed by an exact
  re-implementation of `get_opt_seq_cost` (a write starts after the latest operation on its key, a read after the
  latest write; `insert_key_map` is a stable sorted insert). It is self-checked against the simulator on random
  orders, and the returned makespan comes from `workload.get_opt_seq_cost` itself.
- Simulated annealing over orders: relocate one transaction (60%), swap two (25%), move a block of 2 to 6 (15%).
  The objective is makespan + 0.01 x (sum of the transactions' end times), which breaks the plateaus of the
  makespan. Checkpoints of the simulator state every 8 positions mean that only the suffix after the first changed
  position is simulated again. The acceptance threshold is drawn before the simulation, so a candidate is dropped as
  soon as its partial cost exceeds the threshold. There are 4 annealing cycles: the first starts from a random order,
  the later ones restart from the best order found.
- Time: each call gets 0.22 s per relevant operation (W1 about 350 s, W2 about 77 s, W3 about 44 s). Time an
  earlier call leaves unused is passed on to the next call. A call stops early when it reaches a general lower bound:
  the longest transaction, or for each key, 1 + (writers - 1) x the minimum writer-to-writer delay + the shortest
  writer's length - 1. On W2 this bound is 33, so W2 stops as soon as it reaches 33. Total about 450 s of the 600 s.
- Nothing is precomputed or specific to the three workloads. The random generator is seeded from the system, and
  the method does not depend on the order of the transactions or on the names of the keys.

Score (`cand-test`, my container, heavily loaded: load average about 45 on 8 CPUs): worst total 228 over 3 runs
(223 = 157+33+33, 228 = 158+33+37, 224 = 158+33+33), relabeled run 229 (ratio 1.004). Each run took about 448 s.

Self-test full check (D0002, one core per run, 600 s limit): score 218 (218 = 153+33+32, 215 = 151+33+31,
217 = 153+33+31), relabeled 217 (0.995 x the score), about 448 s per run.

Limitations: W3 varies between 33 and 37 from run to run. W1 depends on how many iterations the time allows, so
results on a full core may differ from my loaded measurements.
