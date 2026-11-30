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
   max(longest txn, over keys: (#writers - 1) * min pairwise D among the writers (u != v) + shortest writer
   length). It is valid because the writers of a key pairwise conflict, so they form a chain in any order. On
   the official workloads it is 31 / 33 / 25 (W1 / W2 / W3), so only W2 stops early (as soon as it reaches 33);
   W1 and W3 use their full budgets. (Revision 1 fixes a bug of the first version, where the diagonal was not
   excluded and the bound collapsed to the longest transaction, so the stop never fired.)
5. The returned schedule is re-costed with `workload.get_opt_seq_cost`.

There are no stored schedules and nothing depends on labels or the transaction order (rng = `random.Random()`,
seeded from the OS).

**Score (cand-test of this revision, 3 official runs + 1 relabeling, run in parallel on my shared container):**
worst **216** (mean 213.0, best 211). Runs: 212 = 149+33+30, 211 = 148+33+30, 216 = 152+33+31; relabeling
213 = 149+33+31 (ratio 0.986). Each run took 451 s (W2 now stops early; the first version took 538 s, with
official runs 213 / 213 / 212 and relabeling 212: the W1/W3 search is unchanged, so the difference is run-to-run
variance). The pool has no merged candidate yet.

**Limitations.** It uses about 450 s of the 600 s (W1 400 s, W3 50 s), wall-clock bounded, so on a slower or more loaded CPU it does
fewer iterations, and the results would likely be somewhat worse. Only 8 runs measured over both versions: W1 148-152, W3 29-31, and other runs may be worse.
