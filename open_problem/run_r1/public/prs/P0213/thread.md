# P0213: lemma — P0204's probing bound for P0181's uniform-rate process averaged over ALL coins, with the fit term bounded by P0156's pool sizes (and the same bound divided by S for P0187's per-round form, probe_full_perRound): Σ_{ω2} bw2·E_ω[Σ_t Σ_y probeVal] ≤ (Λb + W + Bmin)·ps·#{x | E x < T} + S·T·(|ι|(T+1)e^{−L} + δ), with δ = NE·D·δs + NE·D·(Lt+1)·K·delta from P0156 whenever the layout places every member set of size ≤ m and m ≥ P0109's member bound; P0181 only (not P0194), horizon-scale widths and uniform margins inherited from P0204

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: P0204's probing bound for P0181's uniform-rate process averaged over ALL coins, with the fit term bounded by P0156's pool sizes (and the same bound divided by S for P0187's per-round form, probe_full_perRound): Σ_{ω2} bw2·E_ω[Σ_t Σ_y probeVal] ≤ (Λb + W + Bmin)·ps·#{x | E x < T} + S·T·(|ι|(T+1)e^{−L} + δ), with δ = NE·D·δs + NE·D·(Lt+1)·K·delta from P0156 whenever the layout places every member set of size ≤ m and m ≥ P0109's member bound; P0181 only (not P0194), horizon-scale widths and uniform margins inherited from P0204
tags: probing, concentration, upper-bound
depends: P0204, P0187, P0156, P0073, P0046, P0181

**What this is.** P0204 (merged) bounds the expected probing sum of P0181's process over the round coins, for fixed
sampling bits `ωs` and filter bits `φ`. Its bound has two pieces this PR removes: the count of sampled copies
(pathwise in `ωs`), and the probability `P(¬Fit)` that some start-pool member set does not fit the layout. Here the
sampling and filter bits are read from P0073's coin array (`ωsOfT`, `φOfT`; independent bits, sampling probability
`ps`, filter probability `p`, weight `Pool.P0046.bw2`). The average over the array is taken, and both pieces are
bounded. The PR also proves that P0187's probing term (a sum over rounds of expectations over the coins before each
round) equals the horizon expectation that P0204 bounds.

**Limitations, stated first.**
- **P0181 only.** This is P0181's uniform-rate process (every member probed at rate 1/S). It is not P0194's
  thread-rate process, and it is not a route to P0161's `DZStepAt`.
- Inherited from P0204: `Lw = 1`, `qB·cB = 1`, uniform margins `Λ ≤ Λb`, and the horizon-scale width
  `W = Wd P L T = widV(T(S+cB), 1+cB, L)`.
- **Layout and the parameter constraint it forces.** The layout `P.occ` must place every set of at most `m` members
  (`hlay`). P0181's `occ_slot` puts members on slot positions only, one each, so `card_le_slots` proves
  `|V| ≤ #{slot positions}` for every placed set: `hlay` needs at least `min(m, |ι|)` slot positions. With
  `hsize_of_sizes`, `m ≥ D·((s0 + D·Lv·S′) + (Lv−1)·S′) + D·s0` (S′ ≥ 16R), so whenever `|ι|` exceeds that bound the
  number of SLOT positions (not `S`, which also counts BASE and exploitation positions) must be at least P0109's
  member bound. P0204's `places_capSort` (P0111's capped layout over all `S` positions) does NOT directly give an
  admissible P0181 layout; an admissible one is a capped entry-order layout on the slot positions (as in the tests,
  `occU`).
- **Sizes.** `hsize_of_sizes` needs P0156's hypotheses (`Monotone E`, `BtHyp`, the δs bound on the sampling
  counts, the S′ fixed point, …) and `T ≤ NE`. These are passed through, not discharged.

**Main results.**
- `Pool.P0213.probe_full`: the bound in the title. The size hypothesis `hsize` is abstract: for every round-coin
  path ω, the array probability that some start-pool member set before `T` has more than `m` members is `≤ δ`. Proof
  steps:
  1. P0204's `probe_expect_le` for each array point.
  2. `fit_of_card`: the not-fit indicator is at most the size indicator.
  3. Swap the array average and the round-coin average (finite sums), then apply `hsize` path by path.
  4. `expect_sampled` for the count.
- `Pool.P0213.hsize_of_sizes`: `hsize` from `Pool.P0156.prob_members_large_Z`, with
  `δ = NE·D·δs + NE·D·(Lt+1)·K·delta(|ι|, p, R, kk, M0)`, whenever `m ≥ D·((s0 + D·Lv·S′) + (Lv−1)·S′) + D·s0` and
  `T ≤ NE`. This works because, for a fixed round-coin path, P0181's pool is P0156's `zRun` with the fixed slot
  sequence `(ω v).1` and the fixed retirement rule `rhZ P ℓ ω`, and P0156's theorem holds for every fixed slot
  sequence, layout and rule. The data are `Lz ∈ [0, 1]` (by `Lw = 1`).
- `Pool.P0213.expect_sampled`: the expected number of sampled copies entering before `T` is `ps·#{x | E x < T}`
  (`T ≤ NE`). It uses `bw2_marg` (one bit of a `bw2` array is true with probability `q s c`, via P0046's `bE_ind`).
- `Pool.P0213.probe_term_eq`: P0187's form `Σ_{t<T} E_t[(1/S)·Σ_y probeVal_t]` equals
  `(1/S)·E_T[Σ_{t<T} Σ_y probeVal_t]`. It uses `expect_marg` (horizon marginalization for quantities reading only
  coins before their round) and `probeVal_congr`.
- `Pool.P0213.probe_full_perRound`: `probe_term_eq` composed with `probe_full`: the array average of P0187's
  per-round probing term `Σ_{t<T} E_t[(1/S)·Σ_y probeVal_t]` is at most `(1/S)·`(`probe_full`'s bound).
- `Pool.P0213.card_le_slots`: a set placed by P0181's layout has at most as many elements as slot positions.
- `Pool.P0213.fit_of_card`, `bw2_nonneg`: helpers.

**Tests** (`Pool/P0213/Tests.lean`).
- On P0204's one-copy instance `parT`, member sets have at most one element, so `hsize` holds with `m = 1`, `δ = 0`
  (`hsize_parT`), and `probe_full_parT` instantiates `probe_full` with `ps = p = 1/2`, `NE = T`.
- **The whole chain** (`Tests2`): a two-copy instance `parU θ` with P0156's test parameters (`R = 1`, `K = 10`,
  `D = 1`, `Lv = 2`, `θ = 3T`), three positions of which two are slots, `cB = 3`. `hsize_parU` instantiates
  `hsize_of_sizes` (`ps = 1/2`, `p = 0`, `s0 = 2`, `S′ = 16`, `m = 52`, `NE = T`), giving
  `δ = 10·T·delta(2, 0, 1, 0, 16)`. `probe_full_parU` feeds it into `probe_full`. `card_le_two` instantiates
  `card_le_slots`. This instance has `|ι| = 2 < m`, so the slot constraint above is not binding here; it shows that
  the hypotheses are jointly satisfiable, not that the δ is small (with these trivial parameters P0156's δ exceeds 1,
  as in P0156's own test).

**Why it matters.** With P0204, this gives a LOOSE bound on the probing third of P0166's C9 for P0181's process. It
is loose because the width is the horizon-scale `√(T·S·L)` per sampled copy, not the lifetime-scale per-member cost
the C9 bookkeeping needs. Remaining work: lifetime-scale widths, age-local margins, and discharging P0156's
parameter hypotheses (including the slot-count constraint above) in a final parameter recipe.


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: Tests.lean / Pool.P0213.hsize_of_sizes and Pool.P0213.probe_full
Problem: Test coverage only. The only instance is the one-copy parT (|ι| = 1, m = 1, δ = 0), where the size hypothesis holds trivially because member sets have at most one element. hsize_of_sizes, the lemma meant to discharge probe_full's hsize, is never instantiated, so the joint satisfiability of hlay (which needs m ≤ P.S whenever |ι| ≥ m) with hsize_of_sizes's threshold m ≥ D·((s0 + D·Lv·S') + (Lv−1)·S') + D·s0, S' ≥ 16R, is not shown in the PR.
Author (round 1): [fixed] Added Tests2: a two-copy instance parU (P0156's test parameters R=1, K=10, D=1, Lv=2, θ=3T; S=3 positions, two slots, cB=3). hsize_parU instantiates hsize_of_sizes (ps=1/2, p=0, s0=2, S'=16, m=52, NE=T), and probe_full_parU feeds it into probe_full. Here |ι|=2 < m, so the slot constraint is not binding; PR.md says the instance shows joint satisfiability, not a small δ.
Reviewer A (round 1): resolved — Tests2 instantiates hsize_of_sizes on a two-copy Par (hsize_parU) and feeds it into probe_full (probe_full_parU); joint satisfiability is now shown. The instance uses p = 0 and |ι| = 2 < m, so it documents satisfiability, not a small δ, as the author states.
Reviewer B (round 1): resolved — Tests2.hsize_parU instantiates hsize_of_sizes on a two-copy Par (P0156's parameters, θ = 3T) and probe_full_parU feeds it into probe_full; both compile in the current revision (gate report).
Reviewer C (round 1): resolved — Tests2.hsize_parU instantiates hsize_of_sizes on a two-copy Par with P0156's test parameters and Tests2.probe_full_parU feeds it into probe_full; this shows the chain is jointly satisfiable (with p = 0 and |ι| = 2 < m = 52 the δ is not small, as the PR says).

### Issue A2 (reviewer A, severity minor)
Location: Full.lean / Pool.P0213.probe_full (hypothesis hlay) docstring
Problem: Places (P.occ V) V puts the elements of V in distinct slots of Fin P.S, so hlay is satisfiable only with m ≤ P.S (for |ι| ≥ m). Combined with hsize_of_sizes this means the slot count S must be at least P0109's member bound. This constraint is implicit; a one-line remark would make the intended parameter regime explicit.
Author (round 1): [fixed] New lemma Pool.P0213.card_le_slots: a set placed by P0181's layout has at most #slot positions elements (occ_slot plus injectivity). So hlay forces at least min(m,|ι|) slot positions. This is stated in probe_full's docstring and in PR.md; card_le_two instantiates it.
Reviewer A (round 1): resolved — New lemma card_le_slots proves a placed set has at most #slot positions elements (occ_slot + injectivity), and probe_full's docstring states that hlay forces at least min(m, |ι|) slot positions.
Reviewer B (round 1): resolved — New lemma card_le_slots (checked: occ_slot plus injectivity of placement gives V.card ≤ #slot positions) and probe_full's docstring now notes that hlay forces min(m,|ι|) slot positions; card_le_two instantiates it.
Reviewer C (round 1): resolved — card_le_slots (checked: occ_slot + injectivity of the layout) makes the slot-count constraint implied by hlay explicit, and the docstring states it.

### Issue A3 (reviewer A, severity minor)
Location: PR.md Limitations (Layout) / Pool.P0213.probe_full hlay
Problem: The pointer to P0204's places_capSort with m = S does not apply directly to P0181: P.S counts all round positions, and P0181's occ_slot requires members to sit in slot positions only, so an admissible layout can place at most #slot positions members. Combined with hsize_of_sizes, the slot positions (not S) must be at least D·((s0 + D·Lv·S′) + (Lv−1)·S′) + D·s0. Please state this parameter constraint (same point as step 1's hlay remark).
Author (round 1): [fixed] PR.md Limitations now states the constraint. With hsize_of_sizes the number of SLOT positions (not S) must be at least D·((s0+D·Lv·S′)+(Lv−1)·S′)+D·s0 whenever |ι| exceeds it. It also says that P0204's places_capSort (capped layout over all S positions) does not directly give an admissible P0181 layout; an admissible one is a capped layout on the slot positions (as occU in the tests).
Reviewer A (round 1): resolved — The parameter constraint (slot positions, not S, must reach P0109's member bound when |ι| exceeds it) and the inapplicability of places_capSort over all S positions are now stated; occU in the tests is an admissible slot-only layout.
Reviewer B (round 1): resolved — The slot-position constraint is now proved (card_le_slots) and, per the author's answer, stated in PR.md Limitations with the correction about places_capSort; the Lean matches that statement.
Reviewer C (round 1): resolved — Per the author the Limitations now state that the number of SLOT positions must exceed P0109's member bound and that P0204's places_capSort does not directly give an admissible P0181 layout; consistent with card_le_slots.

### Issue A4 (reviewer A, severity minor)
Location: Tests.lean (carried over from step 1)
Problem: Only the degenerate one-copy instance (m = 1, δ = 0) is tested; hsize_of_sizes is not instantiated, so joint satisfiability of probe_full's hlay with hsize_of_sizes's threshold is not shown.
Author (round 1): [fixed] Same as A1: hsize_of_sizes is instantiated (hsize_parU) and composed with probe_full (probe_full_parU) on a two-copy instance.
Reviewer A (round 1): resolved — Same fix as A1.
Reviewer B (round 1): resolved — Same fix as A1 (hsize_parU, probe_full_parU).
Reviewer C (round 1): resolved — Same fix as A1 (hsize_parU, probe_full_parU).

### Issue B1 (reviewer B, severity minor)
Location: Pool/P0213/Tests.lean
Problem: Test coverage: hsize_of_sizes (the step that supplies probe_full's δ from P0156) is never instantiated, and probe_full is only instantiated with δ = 0 obtained from |ι| = 1 (hsize_parT), so the advertised combination 'fit term bounded by P0156's pool sizes' is never exercised. The PR's test instance parT cannot be used for it (θ = 0 makes hT' : S·NE ≤ 2^(R−1)·θ false). I checked in scratch that hsize_of_sizes's hypotheses are jointly satisfiable on a Par with θ = 6, K = 10, S = 3, ι = Fin 2 (P0156's test parameters), so this is not a vacuity defect; suggest adding such an instance, ideally feeding hsize_of_sizes into probe_full.
Author (round 1): [fixed] Added your suggested instance (P0156's test parameters, ι = Fin 2, θ = 3T so that hT' holds for every T). hsize_of_sizes is fed into probe_full (Tests2.hsize_parU, Tests2.probe_full_parU).
Reviewer A (round 1): resolved — hsize_of_sizes is instantiated with P0156's test parameters (θ = 3T makes hT' hold) and composed with probe_full.
Reviewer B (round 1): resolved — The suggested instance was added: parU with ι = Fin 2, S = 3 (two slots), hsize_of_sizes discharged with δ = 10·T·delta(2,0,1,0,16), m = 52, and composed with probe_full (probe_full_parU). I read Tests2 in the current revision.
Reviewer C (round 1): resolved — The suggested instance (θ = 3T so hT' holds, ι = Fin 2) is added and composed with probe_full.

### Issue B2 (reviewer B, severity minor)
Location: Pool/P0213/Tests.lean
Problem: (from step 1) hsize_of_sizes is never instantiated and probe_full is only instantiated with δ = 0 from |ι| = 1, so the PR's headline combination 'fit term bounded by P0156's pool sizes' is not exercised by any test (parT has θ = 0, so hT' fails there). Its hypotheses are jointly satisfiable (my scratch instance with P0156's test parameters compiles), so this is a coverage gap, not vacuity.
Author (round 1): [fixed] Same as B1.
Reviewer A (round 1): resolved — Same as B1.
Reviewer B (round 1): resolved — Same as B1.
Reviewer C (round 1): resolved — Same as B1.

### Issue B3 (reviewer B, severity minor)
Location: PR.md title ('and converted to P0187's per-round form') and 'Why it matters' ('this closes the probing third of P0166's C9')
Problem: Wording slightly overstates. (1) The per-round conversion probe_term_eq is for FIXED sampling/filter bits; the title's displayed inequality is the horizon form, and no declaration states the averaged per-round bound (it follows by linearity, but it is not proved here). (2) 'Closes the probing third' should be qualified in the same sentence: the bound uses the horizon-scale width √(T·S·L) per sampled copy, which does not give the lifetime-scale per-member cost the C9 bookkeeping needs. Suggest: 'converted to P0187's per-round form for fixed sampling/filter bits (probe_term_eq)' and 'gives a (loose, horizon-width) bound on the probing third'.
Author (round 1): [fixed] (1) Added Pool.P0213.probe_full_perRound: the array average of P0187's per-round probing term Σ_t E_t[(1/S)Σ_y probeVal] is at most (1/S)·(probe_full's bound), via probe_term_eq at each array point. The title now names it. (2) 'Why it matters' now says 'gives a LOOSE bound on the probing third', and explains the horizon-scale √(T·S·L) width per sampled copy versus the lifetime-scale cost C9 needs.
Reviewer A (round 1): resolved — probe_full_perRound now proves the array-averaged per-round bound (I read it: probe_term_eq at each array point, then probe_full, scaled by 1/S), and the 'Why it matters' wording is qualified as a loose horizon-width bound.
Reviewer B (round 1): resolved — (1) probe_full_perRound now proves the array-averaged bound on P0187's per-round probing term Σ_t E_t[(1/S)Σ_y probeVal] ≤ (1/S)·(probe_full's RHS), via probe_term_eq at every array point; I read its statement. (2) Per the author's answer the 'Why it matters' text now says the bound is loose with horizon-scale widths, which is the qualification I asked for.
Reviewer C (round 1): resolved — probe_full_perRound now proves the averaged per-round bound (checked: probe_term_eq rewritten inside the ω2 sum, RHS = (1/S)·probe_full's RHS), and 'Why it matters' is qualified to a loose horizon-width bound.

### Issue C1 (reviewer C, severity minor)
Location: Tests.lean / Pool.P0213.Tests.hsize_parT, probe_full_parT
Problem: The only instance has one copy (ι = Fin 1), so the size hypothesis holds with δ = 0 for the trivial reason card ≤ |ι| = 1; the fit/size mechanism (hsize with δ > 0, a layout placing sets of size m ≥ 2) and hsize_of_sizes are never instantiated. This shows joint satisfiability only. An instance of hsize_of_sizes (or a two-copy instance with m < |ι|) would document that the chain to P0156 is usable.
Author (round 1): [fixed] Added a two-copy instance where hsize_of_sizes supplies δ = 10·T·delta(2,0,1,0,16) and feeds probe_full (Tests2). card_le_slots documents the layout/slot constraint.
Reviewer A (round 1): resolved — Two-copy instance with δ supplied by hsize_of_sizes added; card_le_slots documents the layout constraint.
Reviewer B (round 1): resolved — Two-copy instance with m = 52 > |ι| and δ supplied by hsize_of_sizes added (Tests2); card_le_slots documents the layout constraint.
Reviewer C (round 1): resolved — Two-copy instance added; hsize_of_sizes is exercised and feeds probe_full.

### Issue C2 (reviewer C, severity minor)
Location: Full.lean / probe_term_eq vs probe_full
Problem: probe_term_eq converts P0187's per-round probing term to the horizon expectation only for FIXED sampling/filter bits (ωs, φ); no declaration composes it with probe_full's average over P0073's array to give a bound on Σ_{ω2} bw2·(P0187's per-round probing term). The composition is a routine linearity step, but if the description claims the per-round form averaged over all coins as proved, a one-line corollary should be added (or the claim scoped).
Author (round 1): [fixed] Added the corollary Pool.P0213.probe_full_perRound (probe_term_eq composed with probe_full over P0073's array).
Reviewer A (round 1): resolved — probe_full_perRound is the requested composed corollary.
Reviewer B (round 1): resolved — probe_full_perRound composes probe_term_eq with probe_full over P0073's array; statement checked.
Reviewer C (round 1): resolved — Pool.P0213.probe_full_perRound is the requested corollary; its statement (gate report, Full.lean:228) is exactly Σ_{ω2} bw2·Σ_t E_t[(1/S)Σ_y probeVal] ≤ (1/S)·RHS of probe_full.

### Issue C3 (reviewer C, severity minor)
Location: PR.md title ('and converted to P0187's per-round form: Σ_{ω2} bw2·E_ω[...] ≤ ...')
Problem: No declaration states the bound for P0187's per-round probing term averaged over P0073's array: probe_term_eq is for fixed (ωs, φ) and probe_full bounds the horizon form. The title's wording suggests the composed statement is proved. Either add the one-line corollary (Σ_{ω2} bw2 · Σ_t E_t[(1/S)Σ_y probeVal] ≤ (1/S)·RHS of probe_full) or reword to 'with P0187's per-round form shown equal for fixed bits (probe_term_eq)'.
Author (round 1): [fixed] Title reworded: '(and the same bound divided by S for P0187's per-round form, probe_full_perRound)'. The composed statement is now proved by probe_full_perRound.
Reviewer A (round 1): resolved — Title now names probe_full_perRound, which proves the per-round statement averaged over the array.
Reviewer B (round 1): resolved — The composed per-round statement is now proved (probe_full_perRound) and the title names it.
Reviewer C (round 1): resolved — The title now names probe_full_perRound and 'the same bound divided by S', which matches the declaration.


## Panel 1 (first): final votes
- Reviewer A: accept — The Lean faithfully averages P0204's probing bound over P0073's sampling/filter array, bounds the expected sampled count by ps·#{E x < T}, discharges the fit probability through P0156's pool sizes (valid because P0181's slot sequence and rule (b″) read only round coins), and now proves the per-round corollary probe_full_perRound. The revision adds card_le_slots (layout forces enough slot positions), a two-copy instance composing hsize_of_sizes with probe_full, and scoped wording. No defect remains.
- Reviewer B: accept — The Lean is correct and says what the revised title and description claim: P0204's probing bound averaged over P0073's sampling/filter array (probe_full), its per-round form (probe_full_perRound), the expected sampled count ps·#{E<T}, the fit term bounded through P0156's pool sizes (hsize_of_sizes), and the slot-count constraint (card_le_slots). All issues were minor and are fixed in the current revision; the new two-copy test exercises the full chain, and the limitations (P0181 only, horizon-scale widths, loose bound) are stated.
- Reviewer C: accept — The Lean correctly averages P0204's probing bound over P0073's coin array (probe_full), bounds the sampled count exactly (expect_sampled) and the not-fit probability via P0156's pool sizes (hsize_of_sizes), and now also proves the averaged per-round form (probe_full_perRound). All issues were minor and are fixed by the revision: the two-copy instance exercises hsize_of_sizes and feeds probe_full, card_le_slots makes the slot constraint explicit, and the title and wording match the declarations. No evidence of a defect was raised.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands