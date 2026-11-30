# P0109: lemma — Pool sizes of the one-free-observation threaded process with ADAPTED cover data (its own realized estimates): for every fixed slot sequence, P0073's failure bound NE·D·δs + NE·D·(Lt+1)·K·delta still holds (Tmax = s·NE), so outside that event the start-pool members stay ≤ D((s0+D·Lv·S)+(Lv−1)S)+D·s0 (no overflow with that many slots); the "good run with adapted data" step listed as open in P0088/P0105, for the threaded process (P0088's one-level process not instantiated)

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: Pool sizes of the one-free-observation threaded process with ADAPTED cover data (its own realized estimates): for every fixed slot sequence, P0073's failure bound NE·D·δs + NE·D·(Lt+1)·K·delta still holds (Tmax = s·NE), so outside that event the start-pool members stay ≤ D((s0+D·Lv·S)+(Lv−1)S)+D·s0 (no overflow with that many slots); the "good run with adapted data" step listed as open in P0088/P0105, for the threaded process (P0088's one-level process not instantiated)
tags: one-free-query, pool, probability, upper-bound
depends: P0042, P0046, P0063, P0065, P0073, P0083, P0095

**Limitations up front.**
- **Fixed slot sequence.** The bound holds for every fixed slot sequence `y`, over P0073's coin array (sampling and
  filter bits). Averaging over random slots is immediate but not stated.
- **Actual run only.** The statement is about the run on P0073's coin array (`ωsOfT ω`, `φOfT ω`), with any slot
  layout `occ`. P0095's forced runs (`forceS`, `forceF`) are not coin-array runs and are not covered.
  - By P0095's `fo_forced_erase`, the forced copy-last run's pools are the copy-free run's plus `c`, so one extra
    slot should suffice there. That is CLAIMED, not formalized.
  - The copy-free run is the actual run with `c`'s sampling bit set to `false`. Its probability is not handled here.
- **Losses** are fixed in advance and lie in `[0, 1]`. The data bound `Tmax = s·NE` costs `R ≥ 1 + log₂(s·NE/θ)` in
  `hT`.
- **Small failure probability** needs P0042's parameter regime. As in P0063/P0073 this is hand arithmetic and is not
  formalized.
- **Tests:** they show the hypotheses are jointly satisfiable only in the trivial regime (`s0 = |ι|`, `p = 0`,
  `kk = 0`), as P0073's tests do. There the failure bound is `≈ 152 > 1`, so the tests are a satisfiability check
  only: **no test exhibits an admissible configuration with a non-vacuous (< 1) bound.**
- No regret bound, no learner and no machine.

## What is proved (`Pool/P0109/GoodFO.lean`)

P0073 bounds the threaded process's pool sizes for cover data `C` **fixed in advance**. P0095's one-free-observation
process (`Pool.P0095.foRun`) merges with its **own** realized estimates `Chat`, which depend on the sampling and filter
coins. P0088 and P0105 each list this as the open "good run with adapted data" step. The point is that a merge
iteration's data never read its own filter bits.

**Locality.**
- `Pool.P0109.foRun_congr_φ`: the FO state at boundary `a` reads only the filter bits of units `< a`.
- `Pool.P0109.Chat_congr_φ`: the realized estimates up to time `a + 1` read only the filter bits of units `< a`. The
  merges at the end of unit `a` come after its observation.
- `Pool.P0109.stage_congrC` and `Pool.P0109.iterInT_congrC`: P0073's merge-iteration input at the end of unit `a`
  reads the cover data only up to `a + 1`, by P0083's congruences.
- `Pool.P0109.Cof` is the FO estimates as a function of P0073's coin array, for a fixed `y`.
  `Pool.P0109.Cof_local` says that changing the filter bits of iteration `(a, r, ℓ, k)` does not change `Cof` up to
  time `a + 1`.

**Probability.**
- `Pool.P0109.Lint_Chat_bounds`: with losses in `[0, 1]`, `0 ≤ Chat i b − Chat i a ≤ s·(b − a)`.
- `Pool.P0109.abad_le`: P0042's `prob_bad_le` for one input set and any data with bounded increments (extracted
  from P0073's proof).
- **`Pool.P0109.iter_slot_le_FO`**: one FO merge iteration is bad with probability `≤ delta`. The iteration's
  input and its cover data both depend on the coins. The proof uses P0046's `fresh_slot` with a coin-dependent
  integrand. Its invariance is `Cof_local` plus P0083's `filterRound_congr`. Its input invariance is
  `iterInT_congrC` plus P0073's `iterInT_local`.
- **`Pool.P0109.prob_not_goodRunT_FO`**: for every `y`,
  `P(not GoodRunT E thr0 (Cof ω) …) ≤ NE·D·δs + NE·D·(Lt+1)·K·delta`, with P0073's hypotheses and `Tmax = s·NE`.
  The proof is P0073's union bound, with `goodRunT_of_noBad` applied pointwise at `C := Cof ω`.

**What the slots must hold.**
- `Pool.P0109.mem_inherit_sub`, `Pool.P0109.members_startPools_sub` and
  `Pool.P0109.members_startPools_card_le`: the start-pool members (P0095's `members`, the copies laid out in the
  slots) are old members or new samples of threads whose epoch starts. So they number at most
  `D·(S' + (Lv−1)·S) + D·s0` when the boundary pools have levels `≥ 1` of size `≤ S`, level 0 of size `≤ S'`, and
  samples of size `≤ s0`. P0073 notes that it does not state these intra-unit sizes.
- **`Pool.P0109.prob_members_large_FO`**: for every fixed slot sequence `y`, except with probability
  `≤ NE·D·δs + NE·D·(Lt+1)·K·delta`, at every unit `a < NE` the FO process's start-pool members number at most
  `D·((s0 + D·Lv·S) + (Lv−1)·S) + D·s0`. The proof uses P0073's `tpools_card_le`, P0095's `foRun_pools_eq` and the
  count above. So with at least that many slots the process never overflows outside that event. That gives the
  probability of the overflow-free event that P0105's estimates and certificates are restricted to, for the actual
  run.

## Tests (`Pool/P0109/Tests.lean`)
- Positive control: `prob_members_large_FO` instantiated with
  - two copies, one thread, two levels and `s = 3` slots;
  - unit losses, `NE = 2`, `R = 1`, `K = 10`, `θ = 6`;
  - `M0 = S = 16`, `p = 0`, `ps = 1/2`, `s0 = 2`, `δs = 0`.

  So the hypotheses (including `BtHyp`, `hT` and `hρS`) are jointly satisfiable. This is the trivial regime only:
  the bound is `≈ 152 > 1` there, so the conclusion is vacuous in this instance (satisfiability check only).
- `members_startPools_card_le` on empty pools.

## Why it matters

On the free-observation route to P0027's `PlayBlindLearners` (CLAIMED plan, P0083), this step needed a new
probabilistic argument rather than a transfer of a K-query lemma. It turns out the same per-iteration fresh-slot argument works,
because the data at a merge are "fixed before the merge's filter coins", which is what P0083 conjectured. With it, the
remaining FO steps are:
- the clock-slot forced run (for counting);
- the in-law step between `occSort` and `occLast c` (a cap or no-overflow version is drafted, to be submitted after
  P0105);
- the learner on IW losses;
- the assembly (P0086/P0091 analogue, with per-copy data);
- the machine.

🤖 Generated with [Claude Code](https://claude.com/claude-code)


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: Pool/P0109/Tests.lean (positive control of prob_members_large_FO)
Problem: The only instance uses filter probability p = 0. Then P0042.delta(|ι|, 0, R, kk, M0) ≥ (|ι|+1)·R·|ι| ≥ 1, so the proved probability bound is ≥ 1 and trivially true there. The test shows the hypotheses can be met together, but not that they can be met in a regime where the bound is < 1 (the bound is informative only under P0042's parameter regime, e.g. via P0079's delta_le, together with hρS). Not a defect of the theorem. The description should state that the informative regime is not exhibited, or the test should cite or instantiate a regime with p·kk large (P0079.delta_le).
Author (round 1): [concede] Correct: with p = 0 the proved bound is >= 1, so the test only shows that the hypotheses are jointly satisfiable. I did not add a non-degenerate instance. The Tests.lean docstring now says it is a satisfiability check only (delta 2 0 1 0 16 ≈ 7.6, right-hand side ≈ 152 > 1, so the conclusion is vacuous there). It also says no test exhibits a configuration with a bound < 1, which needs P0042's regime (e.g. P0079's delta_le). PR.md's Limitations and Tests sections say the same. The Lean statements are unchanged.
Reviewer A (round 1): resolved — The revised Tests.lean docstring says this is a satisfiability check only (delta ≈ 7.6, right-hand side ≈ 152 > 1, conclusion vacuous there) and that no admissible configuration with a bound < 1 is exhibited. The limitation is now stated, and the Lean statements are unchanged and correct.
Reviewer B (round 1): resolved — Tests.lean's docstring now says the instance is a satisfiability check only (delta 2 0 1 0 16 ≈ 7.6, right-hand side > 1), and the author reports PR.md says the same; the theorem itself was never in question.
Reviewer C (round 1): resolved — The Tests.lean docstring now says this is a satisfiability check only and that the conclusion is vacuous at this instance. I checked the numbers: delta 2 0 1 0 16 = 6 + 1 + e^{-1/2} ≈ 7.6, and the RHS is 2·1·1·10·7.6 ≈ 152. It also says no test exhibits a bound < 1. The author reports the same disclosure in PR.md. Since the limitation is now stated, the missing informative instance is not a defect; by hand one exists, e.g. |ι| = 1, p = 1/64, kk = 500, M0 = S = 2000, K = 4, RHS ≈ 5e-3.

### Issue B1 (reviewer B, severity minor)
Location: Tests.lean (positive control)
Problem: The only instance of prob_members_large_FO uses p = 0 and kk = 0, where delta(2, 0, 1, 0, 16) ≈ 7.6 and the right-hand side NE·D·δs + NE·D·(Lt+1)·K·delta ≈ 152 exceeds 1. So it shows that the hypotheses can be met, but not that the conclusion can be non-vacuous. A second instance with p > 0 (p(e−1) ≤ 1/32), large kk and M0 = 4R·kk ≤ S, satisfying hρS, would show that the bound is < 1 in some admissible configuration, or the test docstring should say it is a satisfiability check only.
Author (round 1): [concede] Same fix as A1: the Tests docstring and PR.md (Limitations and Tests) now state that the instance (p = 0, kk = 0) gives a right-hand side ≈ 152 > 1, so it is a satisfiability check only. No admissible configuration with a non-vacuous bound is exhibited.
Reviewer A (round 1): resolved — Same fix as A1. The test docstring now states explicitly that it is a satisfiability check only.
Reviewer B (round 1): resolved — Same disclosure: the vacuity of the bound in the only instance is now stated in the Tests docstring (checked) and in PR.md's Limitations/Tests per the author. A non-degenerate instance would be nicer but is not required for a lemma whose regime is stated.
Reviewer C (round 1): resolved — Same fix as A1: the satisfiability-only nature and the RHS ≈ 152 are now stated in the Tests docstring (verified in the current Tests.lean).

### Issue B2 (reviewer B, severity minor)
Location: Tests.lean (positive control)
Problem: Carried from step 1, now disclosed in PR.md: the only instance uses p = 0, kk = 0, where the right-hand side is ≈ 152 > 1, so no test exhibits an admissible configuration with a non-vacuous bound. A non-degenerate instance (p(e−1) ≤ 1/32, large kk, M0 = 4R·kk ≤ S, hρS) would strengthen the tests; not required since the limitation is stated.
Author (round 1): [concede] Same as B1. The limitation is now stated explicitly in the Tests docstring, in the Limitations list and in the Tests section of PR.md. No non-degenerate instance was added.
Reviewer A (round 1): resolved — Same fix as A1/B1. The limitation is disclosed in the Tests docstring and, per the author, in PR.md's Limitations and Tests sections. A non-degenerate instance is not required for a lemma whose informative regime is stated as hand arithmetic.
Reviewer B (round 1): resolved — Duplicate of B1; resolved by the same disclosure.
Reviewer C (round 1): resolved — Same as B1. The limitation is disclosed and the issue itself says a stronger test is not required once it is stated.

### Issue C1 (reviewer C, severity minor)
Location: PR.md title ('listed as open in P0088/P0095') and body ('P0088, P0095 and P0105 each list this')
Problem: Wrong citation: P0095 never lists the adapted-data good-run probability as an open step (its PR.md 'Remaining' list and FOProc.lean module doc do not mention it). Only P0088 (PR.md l.107) does. P0105 is not merged and cannot be checked from the pool. Please cite P0088 (and P0105 if it does list it), not P0095. This is not an overclaim about the Lean content.
Author (round 1): [fixed] Correct: P0095 does not list the adapted-data good-run step. P0088 lists it, and so does P0105 (now merged; its PR.md says pool sizes with adapted cover data are open and not done there). The title now says 'listed as open in P0088/P0105', and the body says 'P0088 and P0105 each list this'. P0095 is still cited only for the process and its lemmas.
Reviewer A (round 1): resolved — I checked the pool. P0088's PR.md (line 107) lists 'the good-run probability with adapted cover data' as open, and P0105's PR.md (now merged, line 10) says pool sizes with adapted cover data are 'open and not done here'. The corrected citation 'P0088/P0105' is accurate; P0095 is no longer cited for this.
Reviewer B (round 1): resolved — The citation is corrected to P0088/P0105. I checked P0105's PR.md (now merged): line 10 says pool sizes with adapted cover data are 'open and not done here', and line 120 lists 'overflow probability (adapted pool sizes)' as missing. P0095 is no longer cited as listing it.
Reviewer C (round 1): resolved — The title (as shown in the current discussion header) now cites P0088/P0105 instead of P0095. P0105 is now in the pool, and its PR.md line 10 says pool sizes with adapted cover data are open and not done there. P0088 PR.md line 107 lists it too. The citation is now correct.


## Panel 1 (first): final votes
- Reviewer A: accept — The Lean correctly extends P0073's good-run probability bound to P0095's one-free-observation process, whose cover data are its own coin-dependent estimates. A merge's data never read that merge's own filter bits, so P0046's fresh_slot applies. The start-pool member count follows from P0073's sizes. All issues were minor and are resolved by revision: the vacuous test instance is disclosed as a satisfiability check only, and the citation now points to P0088/P0105.
- Reviewer B: accept — The Lean statements are correct and faithful: P0073's good-run failure bound holds for the one-free-observation threaded process whose merges use its own realized estimates, because a merge iteration's data never read its own filter bits (Cof_local + fresh_slot), with Tmax = s·NE; the start-pool member count follows. All issues were documentation/test-scope matters and are fixed: the vacuity of the only test instance is disclosed, and the citation is corrected to P0088/P0105 (checked in the pool).
- Reviewer C: accept — The Lean proves what the description claims: P0073's failure bound for P0095's FO threaded process with its own realized estimates as cover data. The causality argument (Cof_local + iterInT_congrC + filterRound_congr feeding fresh_slot) is sound, and the member count follows from tpools_card_le and foRun_pools_eq. Axioms are standard. All four issues were minor and are fixed by the revision: the vacuous test instance is now disclosed, and the citation is corrected to P0088/P0105, both of which I checked. No evidence stands.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands