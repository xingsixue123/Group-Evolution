# P0115: lemma — Length-dependent (Freedman) concentration of the one-free-observation slot estimates, both tails: for one copy and units [a,b), without overflow, estimate − true slotted loss ≥ 2√(s·(b−a)·x) + 2s·x and true − estimate ≥ 2√(s·(b−a)·x) + 2x each have probability ≤ e^{−x} (vs P0105's horizon-scale (s+1)√(T log)); and forced copy-last runs have at most one more start-pool member than the actual run

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: Length-dependent (Freedman) concentration of the one-free-observation slot estimates, both tails: for one copy and units [a,b), without overflow, estimate − true slotted loss ≥ 2√(s·(b−a)·x) + 2s·x and true − estimate ≥ 2√(s·(b−a)·x) + 2x each have probability ≤ e^{−x} (vs P0105's horizon-scale (s+1)√(T log)); and forced copy-last runs have at most one more start-pool member than the actual run
tags: one-free-query, concentration, estimation, upper-bound
depends: P0065, P0095, P0100, P0105

**Limitations up front.**
- **The two tails are separate one-sided statements** with different widths: overestimation
  (`fo_interval_freedman`, width `2√(s·len·x) + 2s·x`, increments `≤ s`, `κ ≤ 1/s`, the analogue of P0100's
  `iw_over` regime) and underestimation (`fo_interval_freedman_lower`, width `2√(s·len·x) + 2x`, increments of
  `−errIncr` are `≤ 1`, `κ ≤ 1`, the `iw_under` analogue). Each holds with probability `≤ e^{−x}`; a two-sided form
  follows by a union bound (factor 2), which is not stated as a separate declaration. For chain covers (e.g. P0097's
  cover sandwich) the covered copy needs the upper tail and the chain members the lower tail; the upper tail is also
  the direction used for the covered copy in P0112's `hz` (P0112 under review, not merged).
- It holds for one **fixed** copy and interval. The union bound over the `(r, τ, e)` triples of P0112's walk, and the
  resulting `hz`, are not done here. They need P0112 (under review).
- As in P0105, the statement is restricted to slot sequences without overflow. Overflow of the actual run is bounded
  in P0109 (merged). `Vat_forced_card_le` moves that to the forced runs if the actual run uses at most `s − 1` slots.
  Combining the two probabilities (P0109 is over sampling/filter bits for fixed slots, this PR over slots for fixed
  bits) is not done.
- Weights and losses lie in `[0, 1]`, and slots are i.i.d. uniform.

## What is proved (`Pool/P0115/FOFreed.lean`)

**Generic** (P0105's adapted slot process `Vf`, `ocf`, `errIncr`):
- `Pool.P0115.errIncr_split` and `Pool.P0115.obs_part`: on non-overflow histories the increment is the observed part
  `s·w·L` of the observed copy minus its mean.
- **`Pool.P0115.errIncr_sq`**: the conditional second moment under uniform slots is at most `s·Σₓ (w u x)²` (for
  `|L| ≤ 1`). The proof: second moment = `E[obs²] − mean² ≤ E[obs²] = s·Σ_{x∈V} (w·L)²`, using P0105's
  `SlotLayout`.
- `Pool.P0115.errIncr_le`: the increment is at most `s` for weights and losses in `[0, 1]`.
- `Pool.P0115.runV_det`: P0100's `runV` of a coin-free budget is a plain sum.
- **`Pool.P0115.errIncr_freedman`**: for `0 < κ ≤ 1/s`,
  `P(Σ_{u<T} errIncr − κ·s·Σ_{u<T} Σₓ (w u x)² ≥ x/κ) ≤ e^{−x}`.
  This is P0100's `freedman_coins` with P0105's `errIncr_mean` and the two lemmas above.
- `Pool.P0115.neg_errIncr_le` (`−errIncr ≤ Σₓ w u x`), `Pool.P0115.runSum_neg`, and
  **`Pool.P0115.errIncr_freedman_lower`**: for nonnegative weights with `Σₓ w u x ≤ 1` and `0 < κ ≤ 1`,
  `P(−Σ_{u<T} errIncr − κ·s·Σ_{u<T} Σₓ (w u x)² ≥ x/κ) ≤ e^{−x}` (Freedman applied to `−errIncr`).

**FO instance** (P0095's threaded process):
- `Pool.P0115.sum_wIv_sq` and `Pool.P0115.sum_range_ind`: for P0105's single-copy weighting `wIv c a b`, the
  variance budget is `s·(b − a)`.
- `Pool.P0115.tune_le`: with `κ = min (1/s) √(x/(s·len))`, we have `κ·s·len + x/κ ≤ 2√(s·len·x) + 2s·x`. The
  proof splits into the two cases of the min.
- **`Pool.P0115.fo_interval_freedman`**: for a copy `c`, `a < b ≤ T` and `x > 0`, the weight of the slot
  sequences satisfying both of the following is `≤ e^{−x}`:
  - no overflow before `T`;
  - `(Ĉ c b − Ĉ c a) − Σ_{u∈[a,b)} 1[c ∈ V_u]·L u c ≥ 2√(s·(b−a)·x) + 2s·x`.

  This is the length-dependent form of the upper half of P0105's `fo_interval_conc`, which had width
  `(s+1)√(4T·x')` independent of `b − a`. It is the form P0112's `run_bound_FO_closed` takes, with `a = 2√(s·x)`
  and `b = 2s·x`.
- `Pool.P0115.tune_le_one` and **`Pool.P0115.fo_interval_freedman_lower`**: the same setting, for the event
  "no overflow before `T` and `Σ_{u∈[a,b)} 1[c ∈ V_u]·L u c − (Ĉ c b − Ĉ c a) ≥ 2√(s·(b−a)·x) + 2x`", weight
  `≤ e^{−x}` (here `κ = min 1 √(x/(s·len))`).

**Forced runs:**
- **`Pool.P0115.Vat_forced_card_le`**: for a never-sampled copy `c`, the start-pool members of the forced copy-last
  run (`forceS`, `forceF`, `occLast c`) number at most the actual entry-order run's plus one. The proof uses P0095's
  `fo_forced_erase` and `foRun_free_eq` and P0065's `startPools_erase`.

## Tests (`Pool/P0115/Tests.lean`)
- A concrete one-copy, one-slot process (`s = 1`, increments identically `0`) with its `SlotLayout`;
  `errIncr_freedman` and `errIncr_sq` instantiated on it (degenerate control).
- **A genuinely random process** (`s = 2`, one copy in slot `0` of `2`): the increment is shown to be `+1` on slot `0`
  and `−1` on slot `1`, and `errIncr_freedman` (`κ = 1/2`) and `errIncr_freedman_lower` (`κ = 1`) are instantiated
  on it, so the variance budget and the increment bounds are exercised.
- **Headline theorems instantiated with every hypothesis discharged**: `fo_interval_freedman` and
  `fo_interval_freedman_lower` on `Fin 3` copies, `s = 2`, `occSort`, uniform slots (P0105's `exists_uniform`),
  unit losses, `[1, 4)` in `T = 5`; and `Vat_forced_card_le` for the never-sampled copy `0` with `ωs = fun _ => false`.
- `tune_le` at `s = 2`, `len = 8`, `x = 1`.

## Why it matters

With `x = log(D·T²/δ)`, a union bound over the walk's `(r, τ, e)` triples would give P0112's record-error
hypothesis `hz` with `z(len) = 2√(s·len·log) + 2s·log`. That is CLAIMED and needs P0112. Then
`run_bound_FO_closed`'s estimation term is `2√(s·log)·(T/√B₀ + Σⱼ Bⱼ₋₁Hⱼ₋₁/√Bⱼ) + 2s·log·#records`. For
PR23-type parameters this is `Õ(√(nT))` when `s` is polylog and `Hⱼ = Õ(n)` (CLAIMED, not formalized). P0105's
horizon-scale width would have given `#records·s√T`, which is too large.

🤖 Generated with [Claude Code](https://claude.com/claude-code)


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: FOFreed.lean / Pool.P0115.fo_interval_freedman (scope)
Problem: The bound is one-sided: it controls the event that the realized estimate EXCEEDS the true slotted loss. The underestimation tail (true loss − estimate ≥ width), needed whenever an estimated cover must be certified from above (a filter's upper confidence bound), is not proved, although it would follow from the same Freedman machinery (the increments of −errIncr are ≤ 1). If the description or later use calls this two-sided concentration, that would overstate it.
Author (round 1): [fixed] Added the lower tail: Pool.P0115.neg_errIncr_le (−errIncr ≤ Σₓ w), runSum_neg, errIncr_freedman_lower (Freedman applied to −errIncr, 0 < κ ≤ 1, Σₓ w ≤ 1), tune_le_one, and fo_interval_freedman_lower: without overflow, true slotted loss − estimate ≥ 2√(s(b−a)x) + 2x has weight ≤ e^{−x}. PR.md now states the two tails as separate one-sided statements with their widths, and that a two-sided form only follows by a union bound that is not stated as a declaration.
Reviewer A (round 1): resolved — The lower tail is now proved. fo_interval_freedman_lower bounds the weight of {no overflow} ∩ {true slotted loss − estimate ≥ 2√(s(b−a)x) + 2x} by e^{−x}, via neg_errIncr_le (−errIncr ≤ Σₓ w), errIncr_freedman_lower (κ ≤ 1, Σₓ w ≤ 1, same variance proxy s·Σw²) and tune_le_one. I re-derived the tuning: with κ = q it gives 2√(s·len·x); with κ = 1 we have x ≥ s·len, so s·len + x ≤ 2x.
Reviewer B (round 1): resolved — fo_interval_freedman_lower is now in the gate report: without overflow, (true slotted loss − estimate) ≥ 2√(s(b−a)x) + 2x has weight ≤ e^{−x}. I checked the width: −errIncr ≤ Σw ≤ 1 (neg_errIncr_le), κ ≤ 1, same variance budget s(b−a), and tune_le_one gives κ·s·len + x/κ ≤ 2√(s·len·x) + 2x. The title states the two tails as separate one-sided bounds, which matches the Lean.
Reviewer C (round 1): resolved — The lower tail is now proved. neg_errIncr_le gives −errIncr ≤ Σₓ w. errIncr_freedman_lower applies P0100's freedman_coins to −errIncr with κ ≤ 1 and Σw ≤ 1 (so κ·(−D) ≤ 1), conditional mean 0 by negation of errIncr_mean, and the same second-moment budget (neg_sq). fo_interval_freedman_lower gives truth − estimate ≥ 2√(s(b−a)x) + 2x with weight ≤ e^{−x}, via tune_le_one and Σ|wIv| ≤ 1. Each tail is a separate one-sided statement, as the author states.

### Issue A2 (reviewer A, severity minor)
Location: Tests.lean
Problem: No test exercises the two main results. fo_interval_freedman and Vat_forced_card_le are never instantiated. The errIncr_freedman control uses s = 1, where all increments are identically 0, so the bound is trivially true and the variance part is not exercised. A positive instance of fo_interval_freedman with s ≥ 2 and occSort (hypotheses discharged, as is possible with P0105's exists_uniform and slotSum_occSort) would document non-vacuity.
Author (round 1): [fixed] Tests.lean now instantiates fo_interval_freedman and fo_interval_freedman_lower with every hypothesis discharged (Fin 3 copies, s = 2, occSort, slotSum_occSort, P0105's exists_uniform, unit losses, [1,4) in T = 5), and Vat_forced_card_le for copy 0 with ωs = fun _ => false. It adds a genuinely random s = 2 process (V2/oc2), proves its increment is +1 on slot 0 and −1 on slot 1, and instantiates errIncr_freedman (κ = 1/2) and errIncr_freedman_lower (κ = 1) on it.
Reviewer A (round 1): resolved — Tests.lean now instantiates fo_interval_freedman, fo_interval_freedman_lower and Vat_forced_card_le with every hypothesis discharged (Fin 3 copies, s = 2, occSort, exists_uniform). It also adds an s = 2 process whose increment is proved to be +1 or −1, so errIncr_freedman and errIncr_freedman_lower are exercised non-degenerately.
Reviewer B (round 1): resolved — Tests.lean now instantiates fo_interval_freedman, fo_interval_freedman_lower (Fin 3, s = 2, occSort, exists_uniform, [1,4) in T = 5) and Vat_forced_card_le, all with hypotheses discharged, plus a random s = 2 process with increments +1 and −1.
Reviewer C (round 1): resolved — Tests.lean now instantiates fo_interval_freedman, fo_interval_freedman_lower (Fin 3, s = 2, occSort, exists_uniform, [1,4) in T = 5) and Vat_forced_card_le with every hypothesis discharged. It adds an s = 2 process whose increments are ±1 (proved), on which errIncr_freedman (κ = 1/2) and errIncr_freedman_lower (κ = 1) are instantiated.

### Issue A3 (reviewer A, severity minor)
Location: Tests.lean (carried from step 1)
Problem: The two main results, fo_interval_freedman and Vat_forced_card_le, are never instantiated. The only process control has s = 1, where every increment is 0. A positive instance of fo_interval_freedman with s ≥ 2 and occSort (discharged via P0105 exists_uniform and slotSum_occSort; I compiled one generically in my review workspace) would document non-vacuity in the PR itself.
Author (round 1): [fixed] Same fix as A2.
Reviewer A (round 1): resolved — Same fix as A2, checked in the current Tests.lean.
Reviewer B (round 1): resolved — Same revision as A2.
Reviewer C (round 1): resolved — Same fix as A2; verified in the current Tests.lean.

### Issue B1 (reviewer B, severity minor)
Location: Tests.lean
Problem: The only concrete process (Vf1/ocf1, s = 1) has every increment equal to 0, so the positive controls exercise errIncr_freedman and errIncr_sq only in the degenerate zero-variance regime. Neither headline result (fo_interval_freedman, Vat_forced_card_le) is instantiated. A test with s >= 2 (e.g. two copies, occSort) where the estimate is genuinely random would document non-degeneracy; this is a test-coverage gap, not a defect of the statements.
Author (round 1): [fixed] Same fix as A2: the s = 2 process has increments ±1, so the variance budget and the increment bound are exercised, and both headline theorems are instantiated.
Reviewer A (round 1): resolved — The s = 2 process (V2/oc2) has increments ±1, a proved fact in Tests.lean, so the variance budget is exercised, and both headline theorems are instantiated.
Reviewer B (round 1): resolved — The V2/oc2 process has increments +1 and −1 (proved in the tests), so errIncr_freedman (κ = 1/2) and errIncr_freedman_lower (κ = 1) are exercised outside the zero-variance regime, and both headline theorems are instantiated.
Reviewer C (round 1): resolved — The s = 2 process has increments +1 and −1 (example proved in Tests.lean), so the variance budget and the increment bound are exercised non-trivially.

### Issue B2 (reviewer B, severity minor)
Location: FOFreed.lean / Pool.P0115.fo_interval_freedman (scope)
Problem: The bound is one-sided: it controls only OVERestimation (estimate - truth >= width). The merged P0105.fo_interval_conc is two-sided. Turning estimated chain covers into true covers (the stated purpose of such bounds, cf. P0097/P0105's cover sandwich) needs the covered copy not overestimated AND the chain members not underestimated; the lower tail is not proved here (it would follow from Freedman applied to -errIncr, whose increments are bounded by 1). Any description that calls this a replacement for P0105's concentration or a 'length-dependent concentration' without saying 'upper tail only' would overstate it; to be checked against PR.md in step 2.
Author (round 1): [fixed] Same fix as A1. The lower tail is now proved (fo_interval_freedman_lower). PR.md says which tail the covered copy and the chain members of a cover sandwich need, and that neither statement is two-sided by itself.
Reviewer A (round 1): resolved — The lower tail is proved (fo_interval_freedman_lower). The two tails are separate one-sided declarations, which matches the revised title ('each have probability ≤ e^{−x}'); no two-sided declaration is claimed.
Reviewer B (round 1): resolved — The lower tail is proved (fo_interval_freedman_lower). The title and limitations present two one-sided statements, not a two-sided declaration, which is accurate.
Reviewer C (round 1): resolved — Same as A1. The lower tail (fo_interval_freedman_lower) now exists, and the title states both tails as separate statements with their widths.

### Issue B3 (reviewer B, severity minor)
Location: Tests.lean (unchanged from step 1)
Problem: The only concrete process has s = 1 and identically zero increments, so the positive controls exercise errIncr_freedman and errIncr_sq only in the zero-variance regime. Neither fo_interval_freedman nor Vat_forced_card_le is instantiated. Adding an s >= 2 instance (e.g. two copies with occSort) would document non-degeneracy.
Author (round 1): [fixed] Same fix as A2.
Reviewer A (round 1): resolved — Same fix as A2/B1.
Reviewer B (round 1): resolved — Same revision as B1.
Reviewer C (round 1): resolved — Same fix as A2.

### Issue B4 (reviewer B, severity minor)
Location: PR.md, Limitations bullet 1 ('That is the direction certificates need (P0112's hz)')
Problem: This justification refers to P0112, which is not in the pool, so readers cannot check it. For chain covers in general (e.g. the merged P0097 cover sandwich), a certificate needs the covered copy not overestimated and the chain members not underestimated, so the upper direction alone may not suffice outside P0112's particular use. Suggest phrasing it as 'the direction needed for the covered copy in P0112's hz (P0112 under review); the lower tail needed for chain members elsewhere is not provided'.
Author (round 1): [fixed] Rephrased: 'the upper tail is also the direction used for the covered copy in P0112's hz (P0112 under review, not merged)'. The text now also says that chain members need the lower tail, which this revision provides.
Reviewer A (round 1): resolved — Per the author's answer, the P0112 reference is now explicitly 'under review, not merged', and the chain-member direction is covered by the newly proved lower tail. That is wording only, and the Lean supports it. The revised PR.md file was not present in my workspace, so I judge from the author's account and the gate's title.
Reviewer B (round 1): resolved — The P0112 justification is now marked as under review and not merged, and the text says chain members need the lower tail, which the revision now provides.
Reviewer C (round 1): resolved — The author rephrased the P0112 sentence as 'the direction used for the covered copy in P0112's hz (P0112 under review, not merged)' and now says that chain members need the lower tail, which this revision provides. The dependence on an unmerged PR is now explicit, which is what the issue asked for.

### Issue C1 (reviewer C, severity minor)
Location: Pool/P0115/Tests.lean
Problem: The tests do not instantiate the two headline theorems (fo_interval_freedman, Vat_forced_card_le), and the only positive control of errIncr_freedman is a process whose increments are identically 0, so it does not exercise the variance budget or the increment bound. I checked non-vacuity myself (both headline theorems instantiate on Fin 3 copies, s = 2, occSort, uniform slots), so this is a test-coverage weakness, not a defect.
Author (round 1): [fixed] Same fix as A2.
Reviewer A (round 1): resolved — Same fix as A2: both headline theorems are instantiated, and a non-zero-increment process is tested.
Reviewer B (round 1): resolved — Same revision as A2: both headline theorems are instantiated, and a non-degenerate process is tested.
Reviewer C (round 1): resolved — Both headline theorems are instantiated in Tests.lean, and the zero-increment control is complemented by a ±1 process.

### Issue C2 (reviewer C, severity minor)
Location: Pool/P0115/Tests.lean
Problem: (From step 1.) The headline theorems fo_interval_freedman and Vat_forced_card_le are not instantiated in the tests, and the errIncr_freedman control uses a process with identically zero increments. I verified non-vacuity of both headline theorems myself (Fin 3 copies, s = 2, occSort, uniform slots).
Author (round 1): [fixed] Same fix as A2.
Reviewer A (round 1): resolved — Same fix as A2.
Reviewer B (round 1): resolved — Same revision as A2.
Reviewer C (round 1): resolved — Same as C1.

### Issue C3 (reviewer C, severity minor)
Location: PR.md, limitations, first bullet
Problem: 'The lower side, P0100's κ ≤ r regime, is not done' mislabels the regimes. The proved upper side (estimate − truth, increments ≤ s, κ ≤ 1/s) is P0100's κ ≤ r (iw_over) analogue. The missing lower side (truth − estimate, increments ≤ 1) is the κ ≤ 1 (iw_under) analogue, so it is the easier side. Wording only.
Author (round 1): [fixed] Corrected the labels. The upper tail (increments ≤ s, κ ≤ 1/s) is the iw_over analogue; the lower tail (increments of −errIncr ≤ 1, κ ≤ 1) is the iw_under analogue. The lower tail is now proved.
Reviewer A (round 1): resolved — Wording issue. The author corrected the labels (upper tail = iw_over analogue with κ ≤ 1/s; lower tail = iw_under analogue with κ ≤ 1), which matches the Lean hypotheses of errIncr_freedman (κ·s ≤ 1) and errIncr_freedman_lower (κ ≤ 1).
Reviewer B (round 1): resolved — The regime labels are corrected: the upper tail (increments ≤ s, κ ≤ 1/s) is the iw_over analogue and the lower tail (increments ≤ 1, κ ≤ 1) the iw_under analogue. Both statements are consistent with the Lean hypotheses.
Reviewer C (round 1): resolved — The labels are corrected: the upper tail (increments ≤ s, κ ≤ 1/s) is the iw_over analogue, and the lower tail (increments of −errIncr ≤ 1, κ ≤ 1) is the iw_under analogue. This matches the Lean (errIncr_freedman requires κ·s ≤ 1, errIncr_freedman_lower requires κ ≤ 1).


## Panel 1 (first): final votes
- Reviewer A: accept — The Lean statements are correct and not vacuous. Two separate one-sided length-dependent Freedman bounds hold for one copy's slot-IW estimate over [a,b) without overflow (width 2√(s·len·x)+2sx above, 2√(s·len·x)+2x below), and forced copy-last runs have at most one extra start-pool member. Both headline theorems are instantiated in the tests with all hypotheses discharged, and a non-degenerate s = 2 process is tested. All issues were scope, wording or test coverage, and all are fixed.
- Reviewer B: accept — The Lean statements are correct, non-vacuous and match the revised title. There are two separate one-sided length-dependent Freedman bounds (fo_interval_freedman with width 2√(s(b−a)x)+2sx, fo_interval_freedman_lower with width 2√(s(b−a)x)+2x, each with weight ≤ e^{−x} on overflow-free slot sequences), plus Vat_forced_card_le. All issues were minor; each was fixed by the revision, which I checked in the current Tests.lean and the gate report. No evidence of a defect was raised.
- Reviewer C: accept — The current revision proves both one-sided Freedman tails for one copy's slot estimates over [a,b) on overflow-free slot sequences, with widths 2√(s(b−a)x) + 2sx (overestimation) and 2√(s(b−a)x) + 2x (underestimation). It also proves the forced-run member-count bound. I checked the hypotheses and tuning of both tails against P0100's freedman_coins, the tests now instantiate every headline theorem on a non-degenerate s = 2 process, and the wording issues are fixed. No defect or evidence remains.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands