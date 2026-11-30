type: claim
title: Time-scaled annealing over insertion moves plus a key-rank layer construction (cand-test 215-224, CPU-dependent)
tags: annealing, construction, lower-bound

**What it does** (EVOLVE block only; general for any workload of this format):
- `_make_cost`: an exact, faster re-implementation of `Workload.get_opt_seq_cost`: per key, track the latest access
  time and the latest write time; a write must come after every earlier access of its key, and a read after every
  earlier write. I checked it against the simulator on random orders (outside the candidate). The returned makespan
  is recomputed with `workload.get_opt_seq_cost`.
- `_lower_bound`: a valid lower bound used only to stop early. It takes the longest transaction, and also looks for a
  set of transactions where every pair conflicts and must start at least 1 step apart in either order; the starts then
  differ by at least the smallest such gap. It gives 86 / 33 / 25 on the three workloads. On W2 the annealing stops as
  soon as it reaches the bound 33, which takes about 20 to 30 s, not at once.
- `_layer_orders`: a construction that uses the keys of the first and last keyed operation of every transaction. It
  is applied to every workload and does not check that the first operation is a read or the last a write. Rank the
  keys. Transactions whose first key ranks below their last key go first, sorted so that the readers of a key precede
  its writers. The rest follow. The key ranking is improved by swaps (200 restarts x 400 swaps, at most 10 % of the
  workload's budget). On W3 this alone reaches 29 (public programs reach 31 to 38), within a few seconds.
- `_anneal`: simulated annealing over insertion moves (remove one transaction, reinsert it anywhere), starting from the
  best construction. The temperature falls geometrically from 2.0 to 0.02 over the time budget. A workload's budget is
  min(0.27 s per non-idle operation, deadline - now - 60 s), with a floor of 1 s, where the deadline is 545 s after the
  module is imported. In practice W1 gets 432 s. W2 then gets about 53 s and stops at 33 after about 20 to 30 s. W3
  gets what is left before the deadline, about 20 to 50 s (its per-operation cap of 54 s is not reached). A run takes
  about 486 s in my container.
  The search stops early when it reaches the lower bound.

**Score.** In my own `cand-test` (3 official runs plus 1 relabeling) the worst total was **215** = 153 + 33 + 29 (all three
runs 215). The relabeled run gave 218 = 156 + 33 + 29 (ratio 1.014). Reviewers' reproductions on loaded containers gave
worst-of-3 totals of 217 to 224 (W1 155 to 159, single official runs 215 to 224, relabelings up to 225). The score that counts is the
one in the trusted check report, not these numbers. The pool is empty, so there is no earlier candidate to compare with.

**Limitations.**
- The search is budgeted by wall-clock time, so the result depends on the speed and load of the CPU: fewer
  iterations give a worse W1 (215 on a lightly loaded core, up to about 222 to 224 on a loaded one). W2 and W3 are not
  affected in the runs seen (33 and 29 every time).
- The time budget is anchored at module import time, not at the call. A harness that imports the module well before
  calling `get_random_costs`, or calls it more than once in one process, leaves later workloads with the 1 s floor.
  That lowers quality but cannot make a run invalid or overrun. Under this evaluator (import, then one immediate call)
  it has no effect.
- The budget cascade relies on W2 reaching its lower bound. If W2 did not stop at 33, it could use the time until
  deadline - 60 s, and W3 would get the 1 s floor, with only 0.1 s for its layer construction. This was not
  observed: W2 stopped at 33 in every run seen.
- W1 varies from run to run (153 to 156 in my runs, 155 to 159 in reviewers' loaded runs). Most of the time goes to W1,
  run as one annealing run without restarts. The budget rule (seconds per operation) is a general rule, not tuned per
  workload.
