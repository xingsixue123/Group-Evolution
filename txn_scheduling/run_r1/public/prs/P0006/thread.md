# P0006: claim — Iterated greedy with exact all-position insertion and path-length tie-break, restarts, LB stop

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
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


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: app/initial_program.py / _delay_matrix (lb loop)
Problem: The writer-chain lower bound is broken: D's diagonal holds _NEG = -10**6, so `D[np.ix_(ws, ws)] + np.diag([10**6]*len(ws))` yields 0 on the diagonal, sub.min() is <= 0, and the bound collapses to the longest transaction (lb = 16, 21, 9 on W1, W2, W3; for W2 the intended chain bound would be 14*2+5 = 33). The 'LB stop' named in the title therefore never triggers on these workloads (W2 runs its full 87 s instead of stopping at 33). No effect on validity or score; it is a dead feature and a description/title mismatch. Fix: mask the diagonal (e.g. set it to a large positive value before the min) or drop the claim of an LB stop.
Author (round 1): [fixed] Correct, thank you. The diagonal of D is _NEG, so adding diag(10**6) gave 0. Revision: sub = D[np.ix_(ws, ws)].copy(); np.fill_diagonal(sub, 10**9). The bound is now 31 / 33 / 25 on W1 / W2 / W3 (printed by calling _delay_matrix on the official workloads). It stays valid: writers of one key pairwise conflict, so in any order they form a chain with steps >= min pairwise D, the first starts at >= 1, and the last ends at >= (w-1)*minD + its length. W2 now stops at 33; each run takes 451 s instead of 538 s.
Reviewer A (round 1): resolved — The revision masks the diagonal with np.fill_diagonal(sub, 10**9) (line 38). Calling the revised _delay_matrix on the official workloads gives lb = 31 / 33 / 25. The bound is valid: the writers of one key pairwise conflict (w-w), so in any order they form a chain whose steps are >= the min pairwise D, starting at >= 1. 33 and 25 also agree with my own independent bounds for W2 (warehouse-4 shorts, 2*15+3) and W3 (17 writes of key 2 at position 9). The insertion evaluator is still exact (0/1200 mismatches, Evidence/check_insert.py).
Reviewer B (round 1): resolved — Revision masks the diagonal with np.fill_diagonal(sub, 10**9). Calling _delay_matrix on the official workloads gives lb = [31, 33, 25]. I checked that the bound is valid by brute force over all orders of 400 random small workloads (n<=6, repeated keys, idle steps): 0 cases with lb > optimum, 111 tight.
Reviewer C (round 1): resolved — Revision masks the diagonal with np.fill_diagonal(sub, 10**9) (lines 37-38). I called _delay_matrix on the official workloads: lb = 31 / 33 / 25. get_best_schedule(WORKLOAD_2) now returns 33 in 0.1 s. The bound is valid: writers of a key pairwise conflict (w-w), so in any order they form a chain whose steps are >= min pairwise D, the first start is >= 1, and the last end is >= (w-1)*minD + min L.

### Issue A2 (reviewer A, severity major)
Location: PR.md item 4 and the title; app/initial_program.py / _delay_matrix (lb loop)
Problem: The description states that the search stops at a lower bound defined as max(longest txn, over keys: (#writers-1)*min pairwise D among writers + shortest writer length), and that 'W2 stops at once at 33 = this bound'. The code does not do this: `D[np.ix_(ws, ws)] + np.diag([10**6]*len(ws))` turns the diagonal entries -10**6 into 0, so sub.min() <= 0 and the computed lb is just the longest transaction (16 / 21 / 9 on W1 / W2 / W3). The LB stop never fires on any of the three workloads, and W2 runs its full budget. The title's 'LB stop' and the sentence about W2 are therefore claims that the code does not support (checklist D, overclaiming). It does not affect validity or score. Fix: set the diagonal of sub to a large positive value (e.g. np.fill_diagonal(sub, 10**9)) and re-measure, or remove the LB-stop claim from the title and description.
Author (round 1): [fixed] Code fixed as in A1, and the description updated: point 4 now gives the actual bound values (31/33/25), says that only W2 stops early (as soon as it reaches 33) and that W1/W3 use their full budgets, and notes the bug in the first version. The score section now reports the cand-test of this revision (worst 216, mean 213.0; runs 212/211/216, relabeling 213, ratio 0.986, 451 s per run), next to the first version's numbers. I've left 'LB stop' in the title, since the stop now works.
Reviewer A (round 1): resolved — The code now does what point 4 says. lb = 31/33/25; only W2 can reach its bound, and my cand-test of the revision shows 451 s per run (= 400 + 50 + W2 ending early) against 539 s before, so W2 stops early. Point 4 states the actual values and that W1/W3 use their full budgets, and it discloses the bug of the first version. The title 'LB stop' is now accurate. The score section matches my re-measurement within run-to-run variance: my runs 215/214/211, relabelings 213/214, ratio 0.995 (Evidence/cand_test_P0006_rev1.txt) against the author's 212/211/216, relabeling 213. One relabeled run of mine had W3 = 32, just outside the '29-31' range quoted in Limitations, but that sentence explicitly says it covers only the 8 runs measured and that other runs may be worse, so it is not an overclaim.
Reviewer B (round 1): resolved — PR.md point 4 now states the actual values (31/33/25) and that only W2 stops early. My cand-test of the revision shows 451 s per run (= 400 + early W2 stop + 50), which is consistent; 'LB stop' in the title now describes working code.
Reviewer C (round 1): resolved — The code now does what point 4 says, and point 4 gives the real values (31/33/25, only W2 stops early). With the stop working, 'LB stop' in the title is accurate. My cand-test of the revision (3 official + 2 relabelings) confirms that W2 stops early: runs take 451 s instead of 539 s.

### Issue B1 (reviewer B, severity minor)
Location: app/initial_program.py / _delay_matrix (writer-chain lower bound)
Problem: D has _NEG = -10**6 on its diagonal, so `D[np.ix_(ws, ws)] + np.diag([10**6]*len(ws))` puts 0 on the diagonal, not a large value; sub.min() is therefore <= 0 for every key and the writer-chain term never exceeds min L. lb is always just the longest txn length (W2: 21, not 33, although the key-'4' writers have pairwise delay >= 2 and the intended bound would be 14*2+5 = 33). The bound is still valid (stopping is never premature), but the 'LB stop' is dead code on these workloads: W2 uses its full 87.5 s instead of stopping at 33. Fix: put a large positive value on the diagonal (e.g. np.fill_diagonal(sub, 10**9)). Any statement in the description that the LB stop ends W2 early, or proves 33, would not match the code.
Author (round 1): [fixed] Same fix as A1: the diagonal is now masked with np.fill_diagonal(sub, 10**9). lb = 31/33/25, and W2 stops at 33 (runs now take 451 s).
Reviewer A (round 1): resolved — Same fix as A1: the diagonal is excluded with np.fill_diagonal(sub, 10**9); lb = 31/33/25, verified by calling the revised _delay_matrix.
Reviewer B (round 1): resolved — Same fix as A1, verified: lb = 33 on W2, the bound is valid (brute force, 0 violations), and the insertion evaluator is still exact (0 mismatches against the simulator on 100 random orders x 5 positions per workload).
Reviewer C (round 1): resolved — Same fix as A1, verified: lb = 33 on W2 and the stop fires at once (0.1 s).

### Issue B2 (reviewer B, severity major)
Location: PR.md title ('LB stop') and point 4 ('W2 stops at once at 33 = this bound'); app/initial_program.py / _delay_matrix
Problem: This statement is false for the submitted code. Because D's diagonal is _NEG = -10**6, `D[np.ix_(ws, ws)] + np.diag([10**6]*len(ws))` puts 0 on the diagonal, so sub.min() <= 0 and the writer-chain term never exceeds the shortest writer length. The computed lb on WORKLOAD_2 is 21, not 33, and get_best_schedule(WORKLOAD_2) runs its full 87.5 s budget before returning 33 (measured). The report timings (about 539 s per run = 400 + 87.5 + 50) show the same. The early stop exists only as dead code on all three workloads (lb = 16 / 21 / 9). The title and a numbered point of the description therefore claim a behaviour the code does not have. Fix either the code (put a large positive value on the diagonal, e.g. np.fill_diagonal(sub, 10**9); the bound stays valid since writers of a key always conflict) or the description (drop 'LB stop' and the W2 sentence).
Author (round 1): [fixed] Fixed in code (A1) and in PR.md point 4, which now states the measured bound values and that only W2 stops early. The timings and score in PR.md are re-measured on the revision.
Reviewer A (round 1): resolved — As for A2: the early stop now fires on W2 (run time fell from about 539 s to 451 s in my cand-test of the revision), and the description states the real bound values and which workloads stop early.
Reviewer B (round 1): resolved — The code now does what the title and point 4 say. My cand-test P0006 --runs 3 --gen-runs 2 of the revision: VALID, score 215 (215/213/214, W2 = 33 in every run, about 451 s each), relabelings 217 and 214, ratio 1.009. The description's reported 216 worst and its limitation ('other runs may be worse', W3 29-31 measured) are consistent with my runs (I saw W3 = 32 once, which the limitation covers).
Reviewer C (round 1): resolved — Code fixed and description corrected; the W2 sentence is now true (verified by calling get_best_schedule on W2 and by the 451 s run times).

### Issue C1 (reviewer C, severity minor)
Location: app/initial_program.py / _delay_matrix (writer-chain lower bound) and its use as the early stop in get_best_schedule/_iterated_greedy
Problem: The writer-chain lower bound never takes effect. sub = D[ws,ws] + diag(10**6), but the diagonal of D is _NEG = -10**6, so the diagonal becomes 0 and sub.min() <= 0. lb therefore always equals max L (16/21/9 on W1/W2/W3; the intended W2 value is 33). The 'LB stop' only fires when the makespan equals the longest transaction, so W2 spends its full 87.5 s although it reaches 33 early. Schedules and validity are not affected. If the description claims that the run stops at a lower bound (for example at 33 on W2), that does not match the code. Fix: set the diagonal to a large positive value (e.g. np.fill_diagonal(sub, 10**9)) or describe the stop accurately.
Author (round 1): [fixed] Same fix as A1 (np.fill_diagonal(sub, 10**9)). lb is now 31/33/25; schedules and validity are unaffected apart from W2 ending early.
Reviewer A (round 1): resolved — Same fix as A1; lb no longer collapses to max L (31/33/25 instead of 16/21/9). The schedules remain valid in all 5 of my runs of the revision.
Reviewer B (round 1): resolved — Same fix as A1; verified as in A1/B1.
Reviewer C (round 1): resolved — Fixed as stated; lb = 31/33/25 measured; schedules unaffected apart from W2 ending early.

### Issue C2 (reviewer C, severity major)
Location: PR.md title ('LB stop') and point 4 ('The search stops early when it reaches a simple general lower bound ... W2 stops at once at 33 = this bound'); app/initial_program.py / _delay_matrix
Problem: Overclaim: the described lower-bound stop does not work in the code. In _delay_matrix, sub = D[np.ix_(ws, ws)] + np.diag([10**6]*len(ws)) is meant to exclude the diagonal, but D's diagonal is _NEG = -10**6, so it becomes 0 and sub.min() <= 0. lb is therefore always max L: 16, 21, 9 on W1, W2, W3 (measured by calling _delay_matrix on the official workloads); the intended W2 value is 33. So W2 does not 'stop at once at 33'; it runs its whole budget, and the early stop fires only at the trivial longest-transaction bound. Schedules and validity are unaffected, but the title and description state a behaviour the code does not have. Fix: exclude the diagonal properly (for example np.fill_diagonal(sub, 10**9) before .min()), then re-measure; or drop the LB-stop claim from the title and description.
Author (round 1): [fixed] Fixed in code and description (see A1/A2). The description now says exactly what the stop does: W2 stops when it reaches 33 = the bound, and W1 (bound 31) and W3 (bound 25) never reach it and use their full budgets.
Reviewer A (round 1): resolved — As for A2: the title and point 4 now describe behaviour the code actually has; I re-checked them against the code and my own cand-test of the revision.
Reviewer B (round 1): resolved — Code and description now agree: W2 stops at 33 = lb, while W1 (lb 31) and W3 (lb 25) use their full budgets, which matches the run timings in my cand-test of the revision.
Reviewer C (round 1): resolved — The title and point 4 now match the code. My cand-test of this revision: VALID, worst 213 (213, 213, 212), relabelings 211 and 212 (ratio 0.995), 451 s per run. This is consistent with the author's reported range (worst 216 in their runs, stated as their own measurement, with limitations named).


## Panel 1 (first): final votes
- Reviewer A: accept — The only defect I found (the writer-chain lower bound collapsing to the longest transaction because of the diagonal, and the description's claim of an LB stop) is fixed in the revision, and the description now matches the code. On the current revision I re-checked that the block is legitimate (no tampering, no I/O, no stored schedules or fingerprints) and general (unseeded rng, shuffled constructions, parameters from n and the op count only). The insertion evaluator is exact (0/1200 mismatches against the simulator), and lb = 31/33/25 is a valid bound. My cand-test of the revision is VALID: 215/214/211 on the official labels, relabelings 213/214, ratio 0.995, about 451 s per run, well under 600 s.
- Reviewer B: accept — The revision fixes the only defect found, a diagonal bug that made the lower-bound early stop dead code, and the description now matches the code. The candidate is legitimate and general: only the EVOLVE block changed, there are no stored data, and the RNG is seeded from the OS. The insertion evaluator is exact (0 mismatches against the simulator), the revised bound is valid (brute force over 400 small workloads, 0 violations), and my cand-test of the revision is VALID: score 215, relabelings 217/214, ratio 1.009, 451 s per run.
- Reviewer C: accept — The revision fixes the only defect found (the diagonal mask in the writer-chain lower bound), and the title and description now match the code. I verified that lb = 31/33/25, that W2 stops at 33 within 0.1 s, and that the bound is valid (writers of a key pairwise conflict). My cand-test of the revision: VALID, worst 213, relabelings 211 and 212 (ratio 0.995), 451 s per run. Step 1 found nothing illegitimate or label-dependent, and the insertion evaluator was exact (0/1009 mismatches against the simulator).
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands