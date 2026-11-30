# P0002: claim — Simulated annealing on an exact fast re-implementation of the cost, with per-workload time budgets

Status: withdrawn; review panels: 1; revisions: 1

## Description (PR.md)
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


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: Pool/P0002/app/initial_program.py / get_best_schedule.anneal (block move)
Problem: ln = rnd.randint(2, 6) and i = rnd.randrange(n - ln + 1) raise ValueError when the workload has fewer transactions than ln (2 <= n <= 5); likewise j = rnd.randrange(n - 1) is fine but the block move is not guarded. The method is therefore not quite 'any workload of this format'. Does not affect the official or relabeled 100-transaction runs.

### Issue A2 (reviewer A, severity minor)
Location: PR.md, 'Time' and 'Limitations'
Problem: Small factual inaccuracies: budgets are 331.5 s / 72 s / 44 s per the code, not about 350 / 77 / 44; and W3 range '33 to 37' does not include the self-test's 31-32. Neither changes what the candidate does or overstates its score.

### Issue A3 (reviewer A, severity minor)
Location: Pool/P0002/app/initial_program.py / get_best_schedule.anneal (block move)
Problem: (from step 1) the block move raises ValueError for workloads with 2..5 transactions; unreachable on the evaluated 100-transaction workloads.

### Issue B1 (reviewer B, severity minor)
Location: PR.md, 'Time' bullet
Problem: The stated per-call budgets 'W1 about 350 s, W2 about 77 s' do not match the code. _RATE*nops gives 331.5 s for W1 (1507 relevant ops) and 72.2 s for W2 (328 ops). W3 (44 s) and the total (about 450 s) are correct. Suggest correcting the numbers.

### Issue C1 (reviewer C, severity minor)
Location: Pool/P0002/app/initial_program.py / get_best_schedule budget (_RATE * nops)
Problem: The time budget grows linearly with the number of constraining ops and has no total cap. For these three workloads it totals about 448 s, which is safe. A workload with about 35% more ops would push one evaluation past the 600 s limit. This does not affect this task's check (relabeling keeps the op counts) and is only a robustness remark.

### Issue C2 (reviewer C, severity minor)
Location: PR.md / Time bullet
Problem: The per-workload budgets are misstated: the code gives W1 331.5 s (0.22 x 1507 ops) and W2 72.2 s (0.22 x 328), not 'about 350 s' and 'about 77 s'. The total (about 448-450 s) is correct.

### Issue C3 (reviewer C, severity minor)
Location: PR.md / Limitations
Problem: The W3 range 'between 33 and 37' contradicts the PR's own self-test runs (32, 31, 31). The observed range is at least 31-37.

### Issue C4 (reviewer C, severity minor)
Location: Pool/P0002/app/initial_program.py / budget rule
Problem: (From step 1.) The budget grows linearly with op count and has no total cap. It is safe for this task's workloads (about 448 s) but would exceed 600 s on a workload with about 35% more ops.


## Decision: withdrawn — withdrawn by the author