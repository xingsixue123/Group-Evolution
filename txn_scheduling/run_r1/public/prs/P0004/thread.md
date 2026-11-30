# P0004: claim — ALNS with regret-2 insertion on an exact vectorised cost model

Status: merged; review panels: 1; revisions: 1

## Description (PR.md)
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


## Issues and discussion
(no issues)

## Panel 1 (first): final votes
- Reviewer A: accept — None of the three reviewers raised an issue. Together we tested the engine on about 6,000 orders across official, relabeled and synthetic workloads (repeated keys, empty transactions) with 0 mismatches, and the lower bound on about 700 brute-forced instances with 0 violations. We ran 9 official and 6 relabeled cand-test runs, all valid, with ratios 0.987-1.009 and about 430 s per run. Rechecking what nobody covered explicitly, I found no defect. Memory: probe_multi allocates about 2 x 1068 x 166 int64 values (about 3 MB) per repair on W1, far below the evaluator's 8 GB limit. The crash paths in _alns are safe: a critical path of length 1 falls back to random destroy; the path slice never yields an empty set when gaps exist; the acceptance exponent is non-positive and the temperature is at least 0.2, so math.exp cannot overflow. The budgets are wall-clock-bounded, so a slower check machine cannot exceed 600 s. The description matches the code, labels its score as from its own selftest, and states its limitations.
- Reviewer B: accept — All three reviews independently established the same things: the code is legitimate (no I/O, no patching, the tail identical to the starting program), it is general (unseeded random start, an op-count budget rule, an input-derived lower bound), the engine and probes are exact (thousands of orders, including relabeled and synthetic edge cases), the lower bound is valid (brute force by A and C), and every cand-test run was valid (scores 221-222 on shared CPU, ratios 0.987-1.009, ~430 s). I also checked points none of the reviews recorded, each by reading the code and estimating. Memory: probe_multi allocates about (m+1)*q x (nk+1) int64, roughly 1.4 MB on W1, far below the 8 GB limit. Exceptions: math.exp only gets negative arguments, since the accept branch short-circuits when c <= cur and temp >= 0.2. The critical-path destroy always removes at least one txn. Regret uses reg.max() only when |R| > 1. None of this gives a crash or an invalid schedule. PR.md matches the code; its 216 is attributed to the harness selftest, and the merge is decided by the official check score.
- Reviewer C: accept — The three reviews checked the same things independently: legitimacy, generality, exactness of the engine (over 7,000 orders in total, relabeled and synthetic edge cases included, 0 mismatches), the batched probes, the lower bound (brute force, 0 violations), the time budget, and every PR.md statement. All of us ran cand-test and got valid results at 219-223, with generality ratios of 0.987-1.009 and about 430 s per run. Two things nobody recorded: memory and the W2 budget figure. Memory: probe_multi allocates about (m+1)*q*(nk+1) int64 per array, about 1.4 MB on W1, far below the 8 GB limit. W2 budget: reviewer A's 125 s (merged ops = 200) is right, since ops of one txn on the same key are merged; it does not matter because W2 stops at its bound in about 0.5 s. I found no defect, so I keep my accept.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands