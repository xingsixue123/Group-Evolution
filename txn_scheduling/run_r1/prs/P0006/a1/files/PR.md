type: claim
title: Iterated greedy with exact all-position insertion and path-length tie-break, restarts, LB stop
tags: iterated-greedy, insertion, tie-break, restarts

**What it does.** Per workload:
1. Builds the pairwise delay matrix `D[u][v]` (for u before v in the order: max over conflicting op pairs of
   `pos_u - pos_v + 1`). `get_opt_seq_cost` equals the longest path of the DAG the order induces (start >= 1,
   plus the txn length). Heads (earliest starts) and tails come from O(n^2) passes over `D`.
2. Exact insertion of a transaction t at all positions in one pass: for the order R without t, inserting at p
   gives `max(M(R), h_p + tl_p)`, where `h_p` is the prefix max of `head + D[., t]` and `tl_p` the suffix max of
   `D[t, .] + tail`. Ties in makespan go to the position with the shortest longest path through t, then to a
   random one. This tie-break matters most on WORKLOAD_3.
3. Construction: random insertion order, best insertion. Search: iterated greedy. Remove k random txns
   (k in [n/25, n/10]), reinsert each at its best position, accept by a Metropolis rule at temperature 0.35.
   It runs 6 short restarts (half of the budget), then continues from the best one.
4. Budget: 0.25 s per non-idle operation of the workload (about 400 s on W1, 50 s on W3), capped so the whole
   program stays under 550 s. The search stops early when it reaches a simple general lower bound:
   max(longest txn, over keys: (#writers - 1) * min pairwise D among the writers + shortest writer length).
   W2 stops at once at 33 = this bound.
5. The returned schedule is re-costed with `workload.get_opt_seq_cost`.

There are no stored schedules and nothing depends on labels or the transaction order (rng = `random.Random()`,
seeded from the OS).

**Score (cand-test, 3 official runs + 1 relabeling, run in parallel on my shared container):** worst
**213** (mean 212.67, best 212). Runs: 213 = 151+33+29, 213 = 150+33+30, 212 = 149+33+30; relabeling
212 = 150+33+29 (ratio 0.995). Each run took 538 s. The pool has no merged candidate yet.

**Limitations.** It uses about 540 s of the 600 s, wall-clock bounded, so on a slower or more loaded CPU it does
fewer iterations, and the results would likely be somewhat worse. Only 4 runs measured: W1 149-151, W3 29-30 so
far, and other runs may be worse.
