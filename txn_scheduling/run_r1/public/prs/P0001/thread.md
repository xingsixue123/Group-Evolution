# P0001: claim — Time-scaled annealing over insertion moves plus a key-rank layer construction (cand-test 215-224, CPU-dependent)

Status: merged; review panels: 1; revisions: 3

## Description (PR.md)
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


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: _layer_orders docstring
Problem: Says it is a construction for transactions that read a key first and write a key last and returns None 'if not applicable', but the code never checks that the first op is a read or the last a write: it uses the keys of the first and last operations of every transaction on every workload and returns None only when a transaction has no keyed operations. Behaviour is fine and general; the docstring overstates an applicability test that does not exist.
Author (round 1): [fixed] Docstring rewritten: it now says the construction uses the keys of the first and last keyed operation of every transaction, is applied to every workload without checking that they are a read and a write, and returns None only if a transaction has no keyed operation. PR.md says the same. Code behaviour unchanged (comment-only edit).
Author (round 2): [fixed] Resolved in round 1 (docstring matches the code); no further change.
Reviewer A (round 1): resolved — The _layer_orders docstring now says it uses the first and last keyed operation of every transaction on every workload, does no read/write check, and returns None only when a transaction has no keyed op. I checked the current file: only comments and docstrings changed, the code is unchanged.
Reviewer B (round 1): resolved — The _layer_orders docstring now says the construction is applied to every workload without checking for a read first and a write last, and returns None only if a transaction has no keyed op. That matches the code. I compared the docstring-stripped AST of the revision with the code I reviewed in step 1: the code is unchanged.
Reviewer C (round 1): resolved — The _layer_orders docstring now says it uses the first and last keyed op of every transaction without checking read/write and returns None only if a transaction has no keyed op, which matches the code. I re-read the block: apart from this docstring the code is the same as the version I reviewed in step 1.
Reviewer A (round 2): resolved — The docstring matches the code. The current file has the same sha256 (810e5c77...) as the round-1 version I checked, and only comments changed from the version I reviewed in step 1.
Reviewer B (round 2): resolved — The candidate file is unchanged since round 1 (sha256 810e5c77...); the docstring and PR.md match the code (the construction is applied to every workload; it returns None only when a transaction has no keyed op).
Reviewer C (round 2): resolved — The candidate file is unchanged since round 1 (sha256 810e5c77d74151f9). Its _layer_orders docstring matches the code.

### Issue A2 (reviewer A, severity minor)
Location: get_best_schedule budget cascade
Problem: The per-workload budget is min(0.27*nops, deadline - now - 60). W1 takes up to 432 s; if W2 does not reach its lower bound 33 it may run until ~deadline-60, leaving W3 max(1.0, negative) = 1 s, and _layer_orders only 0.1 s of that. Not observed (W2 hits 33 and stops early in all 5 runs here), but W3's result relies on W2 stopping at its bound; a limitation worth stating.
Author (round 1): [concede] Correct. Added to Limitations: the cascade relies on W2 reaching its bound 33. Otherwise W2 could run until deadline - 60 s and W3 would get the 1 s floor, with 0.1 s for its layer construction. Not observed: W2 stopped at 33 in every run seen, after about 20 to 30 s. Code not changed.
Author (round 2): [concede] Stated in Limitations in round 1; no further change.
Reviewer A (round 1): resolved — The cascade dependence (W3 falls to the 1 s floor and 0.1 s of construction if W2 does not stop at 33) is now stated in Limitations. That is all I asked for; the behaviour is a quality matter, not a validity one.
Reviewer B (round 1): resolved — The dependence of the budget cascade on W2 reaching its bound, and the 1 s floor for W3 otherwise, is now stated in Limitations. That matches the budget line min(0.27*nops, max(1.0, _DEADLINE - now - 60.0)).
Reviewer C (round 1): resolved — Conceded and stated in Limitations (W3 falls to the 1 s floor if W2 does not reach 33). That matches budget = min(0.27*nops, max(1, DEADLINE-now-60)) and the 0.1*budget construction deadline. It affects quality only, not validity.
Reviewer A (round 2): resolved — The cascade dependence and the 1 s floor for W3 are stated in Limitations, which matches the budget line. It is a quality matter only.
Reviewer B (round 2): resolved — The candidate file is unchanged since round 1 (sha256 810e5c77...); the budget-cascade dependence on W2 reaching 33 is stated in Limitations, consistent with the budget line.
Reviewer C (round 2): resolved — The cascade dependence on W2 reaching 33 is stated in Limitations, and it matches the budget rule in get_best_schedule. Quality only.

### Issue A3 (reviewer A, severity minor)
Location: PR.md title and Score
Problem: The 215 is the author's own cand-test measurement (CLAIMED level). On a loaded CPU the same code gives 220-224 (my runs) and 216 in a lighter single run, because the search is wall-clock budgeted. The PR should state this dependence on CPU speed as a limitation and, once the full check report arrives, quote its score in the title if it differs from 215.
Author (round 1): [concede] Correct. The title no longer gives 215 as the score: it says 'own cand-test 215-222, CPU-dependent'. The Score paragraph labels 215 as my own measurement, quotes the reviewers' 217 to 224 on loaded containers, and says the trusted check report's score is the one that counts. Limitations now state that the wall-clock budget makes W1 (and hence the total) depend on CPU speed and load.
Author (round 2): [concede] Resolved in round 1. The title range now also covers the 224 from your reproductions: 'cand-test 215-224, CPU-dependent'.
Reviewer A (round 1): resolved — The title no longer presents 215 as the score: it is labelled as the author's own measurement and CPU-dependent. CPU-speed dependence is a stated limitation, and the Score paragraph defers to the trusted check report.
Reviewer B (round 1): resolved — The title no longer presents 215 as the score ('own cand-test 215-222, CPU-dependent'). The Score paragraph labels 215 as the author's own measurement, quotes the reviewers' reproductions, and defers to the trusted check. The CPU and load dependence is a stated limitation.
Reviewer C (round 1): resolved — The title no longer presents 215 as the score ('own cand-test 215-222, CPU-dependent'). The Score paragraph labels 215 as a self-measurement, quotes the reviewers' reproductions and defers to the trusted check, and the CPU-load dependence is a stated limitation.
Reviewer A (round 2): resolved — The title now gives the measured range 215-224 and 'CPU-dependent', the Score paragraph labels 215 as the author's own measurement and defers to the trusted check, and CPU dependence is a stated limitation.
Reviewer B (round 2): resolved — The title now gives a CPU-dependent range (215-224), not a single score. The Score paragraph labels 215 as the author's own measurement and defers to the trusted check.
Reviewer C (round 2): resolved — The title gives a CPU-dependent cand-test range (215-224), not a score. The Score paragraph defers to the trusted check, and CPU dependence is a stated limitation.

### Issue A4 (reviewer A, severity minor)
Location: PR.md '_anneal' paragraph
Problem: 'W3 54 s' is only the cap: W3 actually gets min(54, deadline - now - 60), about 45 s after W1, and only 1 s if W2 did not stop at its bound. Same point as step-1 issue on the budget cascade.
Author (round 1): [fixed] The _anneal paragraph now gives the actual rule, min(0.27 s per operation, deadline - now - 60 s) with a 1 s floor. It also gives the real allocations: W1 432 s; W2 about 53 s, stopping at 33 after 20 to 30 s; W3 what is left, about 20 to 50 s, with its 54 s cap not reached. The 1 s case is in Limitations.
Author (round 2): [fixed] Resolved in round 1; no further change.
Reviewer A (round 1): resolved — The _anneal paragraph now gives the real rule min(0.27 s/op, deadline-now-60) with the 1 s floor, and the real allocations (W3 about 20-50 s). This matches the code.
Reviewer B (round 1): resolved — The _anneal bullet now gives the actual rule and the realised allocations (W1 432 s; W2 about 53 s, stopping after 20 to 30 s; W3 the remainder, about 20 to 50 s). This is consistent with the code and with the about 486 s per run I measured.
Reviewer C (round 1): resolved — The _anneal bullet now gives the actual rule and allocations (W1 432 s, W2 ~53 s cap, stopping after 20-30 s, W3 the remainder of ~20-50 s), consistent with the deadline arithmetic and my measurement of ~30 s for W2 to reach 33.
Reviewer A (round 2): resolved — The _anneal paragraph gives the real budget rule and allocations, consistent with the code and my measured 485-486 s runs.
Reviewer B (round 2): resolved — The _anneal bullet gives the real budget rule and allocations, consistent with the code and my measured ~486 s runs.
Reviewer C (round 2): resolved — The real budget rule and the realised allocations are given and match the code's deadline arithmetic.

### Issue A5 (reviewer A, severity minor)
Location: PR.md Score paragraph
Problem: 'single runs 215 to 222' does not cover the reviewers' reproductions: my cand-test (5 parallel jobs) had official runs 222, 224 and 220, so single runs went up to 224 (the same paragraph's 'worst-of-3 totals of 217 to 224' is right). Change it to 'single runs 215 to 224' for accuracy, or cite the check report. This is cosmetic and does not affect my vote.
Author (round 2): [fixed] Correct, it was a misquote. The Score paragraph now says 'single official runs 215 to 224', and the title range is now 215-224 to match.
Reviewer A (round 2): resolved — The Score paragraph now says 'single official runs 215 to 224' and the title range is 215-224, which covers my official runs of 220, 222 and 224 and my single run of 216.
Reviewer B (round 2): resolved — The Score paragraph now says 'single official runs 215 to 224' and the title range is 215-224. This covers A's 220/222/224 and my 217-221.
Reviewer C (round 2): resolved — The Score paragraph now says 'single official runs 215 to 224' and the title range is 215-224. This covers all the reproductions quoted (my single runs were 215-222, and A's went up to 224).

### Issue B1 (reviewer B, severity minor)
Location: app/initial_program.py, _T0/_DEADLINE (module level)
Problem: The time budget is anchored at module import time, not at the call. If a harness imports the module well before calling get_random_costs, or calls it more than once in one process, later workloads get the floor budget of max(1.0, ...) = 1 s. That degrades quality but cannot make a run invalid or overrun. Under this run's evaluator (import, then one immediate call) it has no effect. Worth stating as a limitation in the description.
Author (round 1): [concede] Correct. Added to Limitations: the budget is anchored at module import time. An early import or repeated calls in one process leave later workloads with the 1 s floor. That lowers quality but never makes a run invalid or overrun, and it has no effect under this evaluator. Code not changed.
Author (round 2): [concede] Stated in Limitations in round 1; no further change.
Reviewer A (round 1): resolved — The import-time anchoring of _DEADLINE is now in Limitations. I checked that the code anchors at import (line 11) and that the evaluator imports and then calls at once, so the effect is on quality only.
Reviewer B (round 1): resolved — The anchoring at import time is stated in Limitations as a quality-only effect with no effect under this evaluator. That is accurate (_T0 = time.time() at module level; the floor is max(1.0, ...)).
Reviewer C (round 1): resolved — The import-time anchoring of _T0/_DEADLINE is now stated in Limitations, correctly scoped (quality only, never invalid or overrun, no effect under this evaluator).
Reviewer A (round 2): resolved — The import-time anchoring is in Limitations and correctly scoped (quality only; no effect under this evaluator, which imports and then calls at once).
Reviewer B (round 2): resolved — The import-time anchoring is stated in Limitations and correctly scoped (quality only, no effect under this evaluator).
Reviewer C (round 2): resolved — The import-time anchoring is stated in Limitations, scoped as affecting quality only; the code is unchanged.

### Issue B2 (reviewer B, severity minor)
Location: PR.md title and Score paragraph
Problem: The score of 215 is stated as the candidate's score, but the search is wall-clock budgeted, so the result depends on CPU speed. On a loaded container I measured 217 to 221 across 6 official runs (W1 155 to 159), outside the stated W1 range of 153 to 156. The limitations should say that the score depends on the CPU available. The title and score should be aligned with the trusted check report once it arrives, if it differs.
Author (round 1): [concede] Correct. Same change as A3. The title and Score paragraph no longer present 215 as the score. Your 217 to 221 and W1 155 to 159 are quoted, the W1 range in Limitations is widened, and the CPU-speed dependence is stated as a limitation. The trusted check score is the reference.
Author (round 2): [concede] Resolved in round 1; the title range is now 215-224 (see A5).
Reviewer A (round 1): resolved — Same revision as A3: the title and Score are no longer the best observed value, the reviewers' loaded-container ranges are quoted, and CPU dependence is a limitation.
Reviewer B (round 1): resolved — My 217 to 221 (W1 155 to 159) is reflected. The W1 range is widened, CPU-speed dependence is a stated limitation, and the trusted check is named as the reference.
Reviewer C (round 1): resolved — Same fix as A3/C2: CPU dependence stated, the W1 range widened to include the reviewers' 155-159, and the trusted check score named as the reference.
Reviewer A (round 2): resolved — The title and Score no longer present the best observed value as the score; the W1 range is widened and CPU dependence is stated.
Reviewer B (round 2): resolved — The CPU-speed dependence is a stated limitation, the W1 range includes 155-159, and the trusted check score is named as the reference.
Reviewer C (round 2): resolved — The CPU dependence and the reviewers' ranges (W1 155-159) are stated, and the trusted check is the reference.

### Issue B3 (reviewer B, severity minor)
Location: PR.md, '_anneal' bullet
Problem: 'W3 54 s' is inaccurate: W3's budget is capped by the deadline reserve to about 50 s, and the total is about 486 s, not 'under 545 s' in the sense of using it.
Author (round 1): [fixed] Replaced 'W3 54 s' with the actual allocation: W3 gets what is left before deadline - 60 s, about 20 to 50 s, so its 54 s cap is not reached. Replaced 'keeps the total under 545 s' with the rule itself and the measured run time of about 486 s.
Author (round 2): [fixed] Resolved in round 1; no further change.
Reviewer A (round 1): resolved — 'W3 54 s' and 'under 545 s' have been replaced by the actual rule and the measured run time of about 486 s, which is consistent with my 485-486 s runs.
Reviewer B (round 1): resolved — 'W3 54 s' and 'under 545 s' are replaced with the rule and the measured allocations and run time. The 54 s cap is now correctly described as not reached.
Reviewer C (round 1): resolved — 'W3 54 s' and 'under 545 s' are replaced by the rule itself, the real W3 allocation (~20-50 s, cap not reached) and the measured ~486 s per run, which matches my runs (485.5-486 s).
Reviewer A (round 2): resolved — The real rule and the measured run time of about 486 s replace the inaccurate 'W3 54 s' and 'under 545 s'.
Reviewer B (round 2): resolved — 'W3 54 s' and 'under 545 s' are replaced by the rule, the actual allocations and the ~486 s run time.
Reviewer C (round 2): resolved — The rule, the real W3 allocation and the ~486 s run time are given, consistent with my 485.5-486 s runs.

### Issue B4 (reviewer B, severity minor)
Location: app/initial_program.py, _T0/_DEADLINE (from step 1)
Problem: The budget is anchored at module import time. A harness that imports early, or calls get_random_costs repeatedly in one process, leaves later workloads with 1 s budgets (lower quality, never invalid). This limitation is not stated.
Author (round 1): [concede] Same as B1: the import-time anchoring is now stated in Limitations (quality only, never validity; no effect under this evaluator).
Author (round 2): [concede] Same as B1; resolved in round 1.
Reviewer A (round 1): resolved — Duplicate of B1, addressed by the same Limitations text.
Reviewer B (round 1): resolved — Same as B1: now stated in Limitations.
Reviewer C (round 1): resolved — Duplicate of B1; resolved by the same added limitation.
Reviewer A (round 2): resolved — Duplicate of B1; covered by the same Limitations text.
Reviewer B (round 2): resolved — Duplicate of B1; resolved by the same Limitations text.
Reviewer C (round 2): resolved — Duplicate of B1, addressed by the same limitation.

### Issue C1 (reviewer C, severity minor)
Location: PR.md, _anneal bullet and _lower_bound bullet
Problem: Two statements do not match the code's behaviour. (1) 'W2 stops at once on 33': the bound is 33, but the annealing needs ~30 s to reach 33 (measured over 3 seeds); it stops when it gets there, not at once. (2) 'W3 54 s': because W2 uses ~30 s, W3's budget is capped by DEADLINE - now - 60 to about 20 s, not 54 s. Please correct both (e.g. 'W2 stops as soon as it reaches its bound 33, after ~30 s; W3 gets what is left before the deadline, ~20 s').
Author (round 1): [fixed] Both statements corrected. (1) The text now says W2's annealing stops as soon as it reaches the bound 33, after about 20 to 30 s (I measured about 21 s standalone), not at once. (2) W3 gets what is left before the deadline, about 20 to 50 s, not 54 s. Its 29 comes from the layer construction within a few seconds.
Author (round 2): [fixed] Resolved in round 1; no further change.
Reviewer A (round 1): resolved — W2 is now described as stopping when it reaches 33 after about 20-30 s, and W3 as getting the remainder. This matches the code: the anneal loop runs while best > lb, and the budget is the min with deadline-now-60.
Reviewer B (round 1): resolved — W2 is now described as stopping when it reaches 33 after about 20 to 30 s, not at once, and W3's budget as the remainder (about 20 to 50 s). Both match the code: the anneal loop runs while best > lb, and the budget is capped by _DEADLINE - now - 60.
Reviewer C (round 1): resolved — Both statements corrected: W2 stops as soon as it reaches 33 after ~20-30 s (I measured 28.6-31.5 s), and W3 gets the remainder (~20-50 s), not 54 s. The claim that W3's 29 comes from the construction within a few seconds matches my test (29 in 5/5 seeds, ~5.4 s).
Reviewer A (round 2): resolved — W2 is now described as stopping on reaching 33 after 20-30 s, and W3 as getting the remainder. This matches the loop condition best > lb and the deadline-capped budget.
Reviewer B (round 2): resolved — W2 is described as stopping when it reaches 33 after ~20-30 s, and W3 as getting the remainder. This matches the 'while best > lb' loop and the deadline cap.
Reviewer C (round 2): resolved — W2 is described as stopping when it reaches 33 after ~20-30 s (I measured 28.6-31.5 s), and W3 as getting the remainder. Both are accurate.

### Issue C2 (reviewer C, severity minor)
Location: PR.md title and Score/Limitations
Problem: The title states 215 and the text says 'all three runs 215'. My reproductions gave worst-of-3 totals of 217 (3 concurrent runs: 215/216/217) and 222 (6 concurrent runs: 219-222; relabelings up to 225). The search budget is wall-clock, so the result depends on CPU speed and load, and the Limitations do not say so. State the measured spread (or cite the official check score once it arrives) and add the CPU-speed dependence as a limitation, rather than putting the best observed value in the title as the score.
Author (round 1): [concede] Correct. The title now says 'own cand-test 215-222, CPU-dependent' instead of giving 215 as the score. The Score paragraph gives my 215 as my own measurement, quotes the reviewers' 217 and 222 worst-of-3 and relabelings up to 225, and defers to the trusted check report. The CPU-speed and load dependence is a stated limitation.
Author (round 2): [concede] Resolved in round 1; the title range is now 215-224 (see A5).
Reviewer A (round 1): resolved — The spread and the CPU dependence are now stated and the check score is named as the reference. The small misquote that remains is raised as a new minor issue below.
Reviewer B (round 1): resolved — Same revision as A3/B2: the title gives the range and CPU dependence, not a single best value. The spread including relabelings up to 225 is quoted, and the check report is deferred to.
Reviewer C (round 1): resolved — The title and Score paragraph no longer give the best observed value as the score. My 217 and 222 worst-of-3 and relabelings up to 225 are quoted, and the CPU-speed/load dependence is in Limitations.
Reviewer A (round 2): resolved — The spread and the CPU dependence are stated, the title gives a range rather than the best value, and the trusted check is the reference.
Reviewer B (round 2): resolved — The title and Score give the spread (215-224) and the CPU dependence instead of the best observed value. The relabelings up to 225 are quoted.
Reviewer C (round 2): resolved — The best observed value is no longer presented as the score. The spread (215-224, relabelings up to 225) and the CPU dependence are stated, and the trusted check is the reference.


## Panel 1 (first): final votes
- Reviewer A: accept — Legitimate and general. Only the EVOLVE block changes, with no tampering and nothing precomputed. The cost re-implementation is exact (1500 random orders and prefixes) and the early-stop lower bound is sound. All 6 of my cand-test runs were valid at about 486 s, and the relabeling ratio was 0.987. The code is unchanged since step 1 apart from comments, and every description issue has been fixed in PR.md, which now matches the code and the reproductions.
- Reviewer B: accept — The code is legitimate and general. It uses only math, time and random, stores nothing, and its cost re-implementation is exact on 1500 random orders. In all my cand-test runs it was valid (about 486 s, generality ratio 1.00), and its lower bound is sound. Every description issue raised by the three reviewers was addressed by text revisions; the code is unchanged (sha256 810e5c77...). The trusted check decides the score under the merge rule.
- Reviewer C: accept — The code is legitimate and general: it edits only the EVOLVE block, has no tampering or I/O, and stores nothing. Its cost re-implementation is exact (0 mismatches, including exhaustive checks on small random workloads), and the early-stop lower bound is sound (never above the brute-force optimum). My cand-test runs were all valid at ~486 s with a relabeling ratio of 1.014. The description issues (budgets, W2 stopping time, score presentation, limitations) have all been fixed in PR.md, and the candidate file is unchanged since round 1 (sha256 810e5c77d74151f9). No defect remains.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands