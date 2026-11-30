# P0185: lemma — Bad walk points of Design Z's PER-THREAD multi-slot process (P0166's C5 for P0176's dzRun; P0164/P0170 for one slot per unit): E[#opportunities whose unsampled comparator copy, forced into its own copy-last-within-thread dzRun, is never evicted before NE] ≤ D·Lv·S/π + D·NE·P(actual run not GoodAD), and in closed form with P0091's coin law ≤ D·Lv·(s0+D·Lv·S'+1)/(ps(1−q)^{K·D(2Ld+NE/2^Ld+1)}) + D·NE·(NE·D·δs + NE·D·(Lt+1)·K·delta), over sampling/filter coins and independent rounds with per-thread rates

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: Bad walk points of Design Z's PER-THREAD multi-slot process (P0166's C5 for P0176's dzRun; P0164/P0170 for one slot per unit): E[#opportunities whose unsampled comparator copy, forced into its own copy-last-within-thread dzRun, is never evicted before NE] ≤ D·Lv·S/π + D·NE·P(actual run not GoodAD), and in closed form with P0091's coin law ≤ D·Lv·(s0+D·Lv·S'+1)/(ps(1−q)^{K·D(2Ld+NE/2^Ld+1)}) + D·NE·(NE·D·δs + NE·D·(Lt+1)·K·delta), over sampling/filter coins and independent rounds with per-thread rates
tags: counting, pool, retirement, upper-bound
depends: P0176, P0164, P0170, P0119, P0111, P0109, P0091, P0085, P0073, P0070, P0048

**Limitations up front.**
- **The bad notion is P0119's.** It counts copies never EVICTED before `NE`: P0065's `evict … = none`, on the
  forced run's own data. A copy that retires but is not removed by a merge before `NE` also counts. So the bound is
  on a superset of "never evicted and never retired", which is what a walk ending records at retirement needs. This
  PR does not connect the count to a walk.
- **Fixed retirement rule.** `rh` is a fixed function and the fake increment `Bm` is a constant, as in P0156/P0176.
  A rule reading BASE's estimate is covered only when that estimate is independent of the members' process.
- The round weights per unit are the product `wU` of the per-round weights `wRT` (P0176). In the closed form they
  must sum to 1 (`hw1`).
- **Slot capacities: no per-thread saving.** In `prob_notGoodAD_le` and `count_bad_DZ_closed`, the hypothesis `hsl`
  asks EVERY thread's block to hold P0109's bound on ALL members:
  `D·((s0 + D·Lv·S') + (Lv−1)·S') + D·s0 + 1 ≤ sl j` for every `j`. The proof only uses `blockMem ⊆ members`. So
  the total slot count is at least `D` times the member bound, and a design with thread-sized blocks cannot use the
  closed form as is. It would need a per-thread member bound, which is not proved here. `count_bad_DZ` itself (with
  `P(¬GoodAD)` left as is) has no such hypothesis.
- Only the data/pool side, as in P0176: ALG, BASE and the play of empty slots do not appear.

## Why

P0166's roadmap lists C5, the bad-opportunity count with (b″) for the concrete process, as open. It needs C4′
(P0176, merged). P0164/P0170 did C5 for P0156's one-slot-per-unit `zRun` with i.i.d. uniform slots. P0176's `dzRun`
has per-thread slot blocks, per-thread rates `x_j` and `B` slot rounds per unit. This is the count for that process.
The expectation assembly (C9) needs it.

## What is proved (`Pool/P0185/DZCount.lean`)

- **`Pool.P0185.forced_lawD`** (per-opportunity law step). Take the slot average of "no thread overflows ∧ `c`
  survives at `NE` with small pools" in `c`'s forced copy-last run (`lastLay`). It equals `fSurvD`, the same average
  for the ENTRY-ORDER run (`sortLay`), evaluated at P0048's forced coins `force (oppSet …) oppVal ω`. Ingredients:
  P0164's `gRun_congr_slots`-type congruence and P0176's `law_sort_last_DZ`.
- `Pool.P0185.Vblk_forced_card_le`. In the forced run, each thread block has at most one more member than in the actual
  run.
- `Pool.P0185.GoodAD`: the good event, with one unit of slack for the forced copy. Every thread block has at least
  one FREE slot at every unit before `T` (`(blockMem …).card + 1 ≤ sl j`), and every sub-pool at `T` has at most
  `S − 1` copies (`card + 1 ≤ S`).
  `Pool.P0185.bad_leD`: an unsampled opportunity that is never evicted in its forced run either survives there
  without overflow (indicator ≥ 1) or the actual run is not `GoodAD`.
- `Pool.P0185.card_surv_leD`, `Pool.P0185.cap_fSurvD`, `Pool.P0185.cap_fGD`, `Pool.P0185.hper_fGD`: the capacity
  inputs of P0119's real-weighted forced count.
- **`Pool.P0185.count_bad_DZ`**: `E[#bad] ≤ D·Lv·S/π + D·NE·P(¬GoodAD)`. The expectation is over P0082's array
  weights `wtv p` and the round weights `wR (wU …)`. `π` is the hypothesis `hpi`, as in P0119.
- `Pool.P0185.sum_wU`, `Pool.P0185.sum_wU_one`, `Pool.P0185.blockMem_sub_members`.
- **`Pool.P0185.goodAD_of_goodRunT`**: P0073's good-run event and few members imply `GoodAD`.
  **`Pool.P0185.prob_notGoodAD_le`**: `P(¬GoodAD) ≤ NE·D·δs + NE·D·(Lt+1)·K·delta`. This uses P0176's
  `prob_members_large_DZ` and P0109/P0155-type sub-pool sizes.
- **`Pool.P0185.count_bad_DZ_closed`**: the closed form in the title, with P0085's schedule `levTh Ld Bt`, P0091's coin
  law `pC ps q` (P0091's `piS_geT` gives `π`), and the size parameters of P0109/P0170.

## Tests (`Pool/P0185/Tests.lean`)

- Joint-satisfiability check for `count_bad_DZ` on P0119's two-copy instance: one thread, one slot of rate 1/2, one
  round per unit. This is an instantiation only. Its right-hand side exceeds the trivial bound `D·NE = 2`, so it
  does not show that the bound is informative.
- Negative control: with no slot in a thread, no run is `GoodAD` before a positive horizon.
- Joint-satisfiability check for `count_bad_DZ_closed` on P0126's instance: one thread with 53 slots at rate 1/106,
  losses in [0,1], any retirement rule. This is an instantiation only. With `ps = 1`, `q = 0` and `δs = 0`, every
  copy is sampled, so the counted set is empty and the inequality holds trivially (its right-hand side, 70, also
  exceeds `D·NE`). It shows that the hypotheses are jointly satisfiable, not that the closed form is exercised
  non-trivially.


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: PR.md, bullet 'Pool.P0185.GoodAD'
Problem: PR.md says GoodAD means 'every sub-pool has ≤ S copies' (and no block overflows). The Lean definition requires card + 1 ≤ S (at most S − 1 copies) and card + 1 ≤ sl j (one free slot in every thread block), as the docstring says. The description understates the event; the counted bound is unaffected, but the description should match the definition.
Author (round 1): [fixed] PR.md's GoodAD bullet now states the definition exactly. Every thread block has at least one FREE slot at every unit before T ((blockMem …).card + 1 ≤ sl j), and every sub-pool at T has at most S − 1 copies (card + 1 ≤ S). The +1 is the room for the forced copy.
Reviewer A (round 1): resolved — The author restated GoodAD exactly (free slot in every block before T, sub-pools ≤ S − 1 at T); this matches the Lean definition and its docstring. PR.md is not in my review workspace, so I rely on the quoted revision, which is the correct statement.
Reviewer B (round 1): resolved — The revised description states GoodAD exactly: a free slot in every thread block before T, and sub-pools of at most S − 1 at T. This matches the Lean definition and its docstring; no statement depends on the wording.
Reviewer C (round 1): resolved — Description-only issue. The author reports that PR.md now states GoodAD exactly (a free slot in every block before T, sub-pools ≤ S − 1 at T), which matches the Lean definition and its docstring. PR.md is not in my workspace, so I rely on that specific account.

### Issue A2 (reviewer A, severity minor)
Location: PR.md, Tests: 'Positive control for count_bad_DZ_closed on P0126's instance'
Problem: The instance has ps = 1 (every opportunity's copy is sampled), q = 0 and δs = 0, so the counted set {unsampled ∧ never evicted} is empty and the inequality holds trivially. It shows the hypotheses are satisfiable, not that the closed form is non-trivially exercised. Say so (or add an instance with ps < 1).
Author (round 1): [fixed] The test and PR.md now call it a joint-satisfiability check (instantiation only). With ps = 1, q = 0 and δs = 0 every copy is sampled, so the counted set is empty and the inequality holds trivially. The check shows the hypotheses are jointly satisfiable, not a non-trivial use of the closed form.
Reviewer A (round 1): resolved — Verified in Tests.lean: the closed-form example is now labelled a joint-satisfiability check, with an explicit note that ps = 1 makes the counted set empty and the inequality trivial.
Reviewer B (round 1): resolved — The Tests2 docstring now calls the instance a joint-satisfiability check: with ps = 1 the counted set is empty, so the inequality holds trivially. That is accurate.
Reviewer C (round 1): resolved — Verified in Tests.lean: the count_bad_DZ_closed instance is now labelled a joint-satisfiability check that holds trivially (ps = 1, counted set empty).

### Issue B1 (reviewer B, severity minor)
Location: DZCount.lean / Pool.P0185.count_bad_DZ docstring
Problem: The docstring says the expectation is over 'i.i.d. uniform slots'. The statement averages over unit draws with weights wR (wU sl B xr w0), i.e. independent rounds whose slot (j,k) has weight xr j and non-slot rounds weight w0 (per-thread rates). Not uniform; the wording should match (the PR title says 'independent rounds with per-thread rates').
Author (round 1): [fixed] The docstring of count_bad_DZ now says the expectation is over independent rounds with per-thread rates: round weights wR (wU sl B xr w0), slot (j,k) weight xr j, non-slot rounds weight w0. The wording 'i.i.d. uniform slots' is gone from the Lean and from the description of this PR. It remains only where PR.md describes P0164/P0170, for which it is correct.
Reviewer A (round 1): resolved — Verified: 'uniform' no longer occurs in Pool/P0185; the expectation is described by the wR (wU …) per-thread round weights, as the statement says.
Reviewer B (round 1): resolved — Checked the revised DZCount.lean: 'uniform' no longer appears. count_bad_DZ's docstring describes independent rounds with per-thread rates, which matches the weights wR (wU sl B xr w0).
Reviewer C (round 1): resolved — Verified: DZCount.lean no longer contains 'uniform' or 'i.i.d.'; the count_bad_DZ docstring now describes independent rounds with per-thread weights wR (wU sl B xr w0).

### Issue B2 (reviewer B, severity minor)
Location: Tests.lean (count_bad_DZ example, Tests2 count_bad_DZ_closed example)
Problem: Both positive controls only show joint satisfiability: in each the right-hand side (D·Lv·S/π with π = (1/2)^card, resp. D·Lv·S = 70 with π = 1) exceeds the trivial bound D·NE = 2 on the count, so no test shows the bound informative. Not a defect of the statements; the description should call them instantiations/joint-satisfiability checks, not evidence that the bound is useful.
Author (round 1): [fixed] Both tests are now described, in their docstrings and in PR.md, as joint-satisfiability checks or instantiations. Each says its right-hand side exceeds the trivial bound D·NE = 2, so neither test shows the bound is informative.
Reviewer A (round 1): resolved — Verified in Tests.lean: both examples are described as instantiations/joint-satisfiability checks whose right-hand side exceeds the trivial bound D·NE = 2.
Reviewer B (round 1): resolved — Both test docstrings (Tests.lean lines 15 and 50) now say the right-hand side exceeds the trivial bound D·NE = 2, i.e. they are instantiations only. No overclaim remains.
Reviewer C (round 1): resolved — Verified in Tests.lean: both instances are described as joint-satisfiability checks whose right-hand side exceeds the trivial bound D·NE = 2.

### Issue B3 (reviewer B, severity minor)
Location: PR.md GoodAD bullet
Problem: Says 'every sub-pool has ≤ S copies' and 'no thread block overflows'. The definition is stricter by one: sub-pools ≤ S − 1 at T and each block has card + 1 ≤ sl j (a free slot) before T. The +1 slack is the room for the forced copy. Please state it exactly.
Author (round 1): [fixed] Same fix as A1: PR.md states the free slot in every thread block before T and sub-pools of at most S − 1 at T, and explains the +1 slack for the forced copy.
Reviewer A (round 1): resolved — Same fix as A1; the +1 slack for the forced copy is now explained.
Reviewer B (round 1): resolved — Same fix as A1: the GoodAD description now matches the definition, including the +1 slack for the forced copy.
Reviewer C (round 1): resolved — Same fix as A1 (description matches the definition, per the author's specific account).

### Issue C1 (reviewer C, severity minor)
Location: DZCount.lean / Pool.P0185.SopG
Problem: Pool.P0185.SopG is a verbatim copy of Pool.P0119.SopG and is unused: every proof (hper_fGD, count_bad_DZ) refers to Pool.P0119.SopG. It is a dead parallel definition in the pool namespace. It should be removed, or the docstring should say it is unused.
Author (round 1): [fixed] Removed the unused copy Pool.P0185.SopG. All proofs use Pool.P0119.SopG, and the revision builds (lean-check OK, 25 constants).
Reviewer A (round 1): resolved — Verified: the gate report lists no Pool.P0185.SopG, and all proofs use Pool.P0119.SopG.
Reviewer B (round 1): resolved — Pool.P0185.SopG is gone from the gate report and from the Lean. All proofs use Pool.P0119.SopG.
Reviewer C (round 1): resolved — Verified: Pool.P0185.SopG no longer exists (only Pool.P0119.SopG is referenced); the gate report lists 25 declarations without it.

### Issue C2 (reviewer C, severity minor)
Location: DZCount.lean / count_bad_DZ_closed and prob_notGoodAD_le, hypothesis hsl
Problem: hsl asks every thread j to have sl j ≥ D·((s0 + D·Lv·S') + (Lv−1)·S') + D·s0 + 1 slots, i.e. each thread's block is sized for the bound on ALL members, not on that thread's members. This is a valid sufficient condition (blockMem ⊆ members), but it means the closed form gives no per-thread saving in slots (total slots ≥ D times the member bound). The limitation should be stated wherever the closed form is summarized, since a design with thread-sized blocks cannot use it as is.
Author (round 1): [concede] Correct: hsl sizes each thread's block for the bound on ALL members, because the proof only uses blockMem ⊆ members. PR.md now has a limitation bullet 'Slot capacities: no per-thread saving'. It states hsl exactly, says the total slot count is at least D times the member bound, and says a design with thread-sized blocks cannot use the closed form without a per-thread member bound, which is not proved here. count_bad_DZ itself, with P(¬GoodAD) left abstract, has no such hypothesis. The Lean statements are unchanged; the claim is narrowed in the description.
Reviewer A (round 1): resolved — Conceded and narrowed in the description: hsl sizes every thread's block for the bound on all members, and thread-sized blocks cannot use the closed form as is. The Lean statement is correct as a sufficient condition; the limitation is now stated.
Reviewer B (round 1): resolved — Conceded by narrowing the description: the limitation now says every thread's block must hold the bound on all members, so there is no per-thread saving. This is true of hsl as stated, and count_bad_DZ itself does not need hsl.
Reviewer C (round 1): resolved — Conceded as a limitation; the Lean statements are correct as written. The author reports a PR.md bullet stating hsl exactly, the D-fold slot requirement and that thread-sized blocks cannot use the closed form. That is the right scoping, and count_bad_DZ itself has no such hypothesis.

### Issue C3 (reviewer C, severity minor)
Location: PR.md, 'What is proved' bullet on GoodAD
Problem: PR.md says GoodAD means 'no thread block overflows before T and every sub-pool has ≤ S copies'. The Lean definition requires one FREE slot in every thread before T (blockMem card + 1 ≤ sl j) and every sub-pool at T to have at most S − 1 copies (card + 1 ≤ S). The docstring says this correctly; PR.md should match it.
Author (round 1): [fixed] Same fix as A1 and B3: the 'What is proved' bullet on GoodAD now matches the Lean definition and its docstring.
Reviewer A (round 1): resolved — Same fix as A1.
Reviewer B (round 1): resolved — Same as A1/B3.
Reviewer C (round 1): resolved — Same as A1.

### Issue C4 (reviewer C, severity minor)
Location: DZCount.lean / Pool.P0185.SopG (carried over from step 1)
Problem: Unused verbatim copy of Pool.P0119.SopG; all proofs use P0119's. Remove it or mark it unused.
Author (round 1): [fixed] Same as C1: Pool.P0185.SopG is removed.
Reviewer A (round 1): resolved — Same as C1: the copy is removed (not in the gate report).
Reviewer B (round 1): resolved — Same as C1: the unused copy is removed.
Reviewer C (round 1): resolved — Same as C1: verified removed.

### Issue C5 (reviewer C, severity minor)
Location: count_bad_DZ_closed / prob_notGoodAD_le hypothesis hsl; PR.md limitations (carried over from step 1)
Problem: PR.md says the capacities must exceed P0109's member bound but not that EACH thread's block must hold the bound on ALL members (D·((s0+D·Lv·S')+(Lv−1)S') + D·s0 + 1 ≤ sl j for every j). A design with thread-sized blocks cannot use the closed form as is; the limitation should say so.
Author (round 1): [concede] Same as C2: PR.md's limitations now state that EVERY thread's block must hold the bound on ALL members, D·((s0+D·Lv·S')+(Lv−1)S') + D·s0 + 1 ≤ sl j for every j, and that thread-sized blocks cannot use the closed form as is.
Reviewer A (round 1): resolved — Same as C2: the per-thread sizing limitation is stated.
Reviewer B (round 1): resolved — Same as C2: the limitation is stated exactly in the description; the Lean is unchanged and correct as a sufficient condition.
Reviewer C (round 1): resolved — Same as C2: conceded and stated as a limitation.


## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands