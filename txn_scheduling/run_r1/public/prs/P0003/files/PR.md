type: claim
title: Exact O(n^2) all-position insertion scan + relocate descent with kicks
tags: local-search, relocate, exact-evaluation

**What it does.** The candidate rewrites `get_opt_seq_cost` in an equivalent pairwise form. If transaction i precedes j and they conflict, then start_j >= start_i + W[i,j], where W[i,j] = max over conflicting op pairs (same key, at least one write) of pos_i - pos_j + 1. Every start is at least 1, and the makespan is max(start + len - 1). Pairs that don't conflict add no constraint, and the pair weights match `get_opt_seq_cost` exactly. Self-checked: no mismatches on several hundred random full and partial orders of each of the three workloads.

Because only the path through a moved transaction t changes, the makespan of inserting t at every position p of the order R (R is the order without t) is max(M(R), H_p + T_p). Here H_p is a prefix maximum of start_R + W[R, t], and T_p is a suffix maximum of W[t, R] + tail_R. So one O(n^2) pass costs all n+1 positions: about 0.5 ms in numpy for n = 100, against about 60 ms when probing each position with the simulator.

The search:
1. Random-order best-insertion construction.
2. Relocate descent: remove a random transaction and reinsert it at its exactly-costed best position, breaking ties at random. Equal moves are accepted, so the search walks plateaus.
3. After 3000 moves without improvement, it restarts from the best order with an 8-transaction segment shuffled.
4. It stops early if the makespan reaches a lower bound computed from the input: the longest transaction, or for each key the chain forced by its writers (they conflict pairwise). On WORKLOAD_2 this bound is 33 and is reached within seconds.

The final schedule is costed with `workload.get_opt_seq_cost`.

**Time.** A shared budget of 510 s from the first call; each call gets 60% of what remains. Measured runs take about 430 s.

**Score (`cand-test`, run in parallel on a shared machine; the score is the worst of 3 random runs, so it varies between calls).** Three independent `cand-test` calls on this exact file gave worst-of-3 totals of 220 (runs 220, 216, 219; mine), 223 (runs 221, 223, 220; reviewer C) and 227 (= 159 + 33 + 35; reviewer A). So expect a score of about 220 to 227, not 220: it varies by at least about 7 between calls. The full check's report decides the score. Relabeled runs: 217 (0.986 x) in my call; neither reviewer reported a relabeled run over the 1.10 limit. The pool has no merged candidate yet.

**Limitations.** The descent is plain and its result varies between runs. Across all runs I know of (mine and the two reviewers'), W1 ranged from 149 to 159 and W3 from 30 to 37; W2 was always 33. Nothing is precomputed or stored: everything comes from the workload passed in.
