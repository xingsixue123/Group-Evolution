# P0226: lemma — P0186's per-run hypotheses ActHyp, and its per-run walk bound, for P0194's process with P0212's ALG, on the good events (P0203 slot + fit, P0216 B̂, P0220 IX, P0224 DA, P0218 record events): pathwise Σ_{u<T}(aPol − ℓ_u(i) − (η/2)·VR) ≤ T·a₀ + Σ_j Bt_{j−1}·nBad_{j−1}·a_j + nBad_{D−1}·c; every ActHyp field and run_bound_mix hypothesis discharged except the good events, the per-round bias bound bmax, the rounding bound δ (with T ≤ 2^L) and the walk-shape parameters; HORIZON-SCALE constants Ψ and α charged per record (not informative at the √(nT) rate); no probability, no expectation

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: P0186's per-run hypotheses ActHyp, and its per-run walk bound, for P0194's process with P0212's ALG, on the good events (P0203 slot + fit, P0216 B̂, P0220 IX, P0224 DA, P0218 record events): pathwise Σ_{u<T}(aPol − ℓ_u(i) − (η/2)·VR) ≤ T·a₀ + Σ_j Bt_{j−1}·nBad_{j−1}·a_j + nBad_{D−1}·c; every ActHyp field and run_bound_mix hypothesis discharged except the good events, the per-round bias bound bmax, the rounding bound δ (with T ≤ 2^L) and the walk-shape parameters; HORIZON-SCALE constants Ψ and α charged per record (not informative at the √(nT) rate); no probability, no expectation
tags: assembly, design-z, walk, upper-bound
depends: P0186, P0212, P0220, P0224, P0208, P0215, P0216, P0218, P0207, P0197

**Limitations first.**
- **Horizon-scale constants (main limitation).** P0186's `ActHyp` has ONE constant `Ψ` for `htrue` and one `α` for
  the learner. Here they are instantiated as `Ψ = widV(T·Rm, Rm, Lc) + T·bmax` (with `Rm = (1 + 1/(Nγ))/wE`) and
  `αT`, which contains `(2L+1)·2δT/η`. P0224's interval `htrue_run` is length-scale (`widV((s'−s)·Rm, …) + Σ_{[s,s')}
  bias`), but it is collapsed here to its `[0, T)` value. Through P0186's `hf`, `Ψ` and `α` are paid on EVERY record,
  including finest-thread ones. Through `hΛ`, every rule margin `Λ' j n` must be at least `Ψ + α + …`, for every
  thread `j` and length `n`. With `hbig`/`hsmall` this forces `c ≥ Ψ` and `a (D−1) ≥ Ψ`. So the per-run bound is at
  least about `#bad·2√(T·Rm·Lc) + (#records)·T·bmax`, and `T·a₀ ≥ T·Ψ/Bt 0`, which is about `T·√(n·Lc/wE)·(1+1/(Nγ))`
  for `Bt 0 = B_min = √(T/n)`. This is NOT informative at the intended √(nT) rate. The margins `≈ √(B_j/x_j)` that
  P0150's thread-rate bookkeeping needs would require a length- or interval-dependent `Ψ` (and `α`), i.e. a change
  of P0186's `ActHyp` interface. That change is not made here. The statements are correct as stated; this PR only
  discharges the hypotheses at this weaker scale.
- **Tests are instantiation checks only.** `run_bound_alg` is NOT instantiated: on P0203's instance `parL` its grid
  hypotheses force `T ≤ 1`, and a non-degenerate instance needs more copies. The `actHyp_alg` example discharges
  every non-event hypothesis but takes all six good events (`hS`, `hfit`, `hB`, `hX`, `hXm`, `hA`) and `hbmax` as
  free hypotheses, and concludes `True`. So no path satisfying the good events is exhibited. P0208's deterministic
  `goodV_parL`/`fits_parL` are stated for `parL`, not for `withAlg parL` (different coin type), so they do not apply
  directly.
- **Pathwise.** The good events are HYPOTHESES (their probabilities are P0203/P0208, P0216, P0218, P0220, P0224's
  bounds; the no-overflow `hfit` is P0185/P0221's `GoodAD` event). The expectation (C9's last step: averaging the
  walk right-hand side with P0207's `exp_walkRHS_round` and paying `T` on the bad events) is not done here.
- The per-round bias of P0224 is assumed `≤ bmax` on the run (`hbmax`); bounding it through the support size
  (≤ pool size on fitting rounds) is not done here.
- Entry-order layout (`hlay : lay = sortLay`), comparator copies of arm `i` on the grid (`harm`, `hE`, `hthr`),
  the rule's margins `Λ c u` dominating P0186's `Λ'` (`hΛ'`), `θ ≥ 0`, `R ≥ 1`, and P0186/P0184's walk-shape
  conditions on `f a c w Λ'` (`hbig`, `hsmall`, `hf`, `hfB`, `hΛ`, `hw`) are hypotheses.
- The learner is P0212's infinite-state ALG (`withAlg`); a finite-state twin is P0225's subject, not used here.
- `V u = (η/2)·VR u` stays on the left; its expectation (P0224's `meanV_le`, summed) is not done here.

**Why.** P0186 (merged) reduces C9's per-run bound for any P0156 `gRun` to the bundle `ActHyp` plus `hup`, `hrule`,
`hcoup`, `hg`, `hBep`. For P0194's process (dzRun with rule (b″) reading B̂) with a concrete learner, every piece now
exists in the pool: learner P0212 (`hL`, `hLB`), IX P0220 (`hIX`, `hIXB` with `drawn := bPol`), `htrue` P0224, slot
tails P0208 (`hlo`) and P0218 (`hup`), B̂ P0216 (`hBh`), rule P0207 (`dz_hrule`), coupling P0197 (`coup_dz`),
`PresAct ⇔ active` P0208/P0215. This PR puts them together, handling the intervals past `T` that P0186 quantifies
over by truncating the true sequences at `T` (the learner's data vanish there).

**Proved.**
`Pool/P0226/Act.lean`:
- `sA_c_zero`, `kE_le_of_le`, `cuR_zero_ge`, `AR_zero_ge`, `VR_zero_ge` (P0212's learner data vanish from the horizon
  on), `cuR_nonneg`, `VR_nonneg`, `sum_trunc`.
- `αT`, `αT_nonneg`, **`learner_all`** (the learner hypothesis on EVERY interval), `ℓt`, `bPt`, `aPt` (truncated
  copy, BASE and ALG losses), `ℓt_nonneg`, **`ix_all`**, **`ixm_all`**, `widV_mono2`, `widV_nonneg`,
  **`htrue_all`** (`Ψ = widV(T·Rm, Rm, Lc) + T·bmax`), **`bh_all`**, `incr_nonneg`, **`lo_all`**.
- **`actHyp_alg`**: `Pool.P0186.ActHyp` for P0194's actual run with P0212's ALG, with
  `ℓ = ℓt`, `cI = cuR (some ·)`, `A = AR`, `Atrue = aPt`, `V = (η/2)·VR`, `cB = cuR none`, `drawn = bpol = bPt`,
  `Bhat = incBD` (B̂'s increments), `α = αT`, `Γ = Lc/(2wEγ)`, `Ψ` as above, `W(m) = 2√(Ls·m/xmin) + 2Ls/xmin`,
  `WD = 0`, `WB(m) = widV(m·cB, max 1 cB, Lb)`.

`Pool/P0226/Run.lean`: `rhD_eq_rhOf`, `aPol_le_one`, `gT`, **`run_bound_alg`**: P0186's `run_bound_mix` for this
run with `hcoup` (P0197's `coup_dz`), `hg` (comparator copies of arm `i`), `hup` (P0218's `hup_len` for the
comparator's record runs, sampled or forced), `hrule` (P0207's `dz_hrule`, with B̂ increments by P0216's `Bh_sum`) and
`hBep` (`Bep = 1`) discharged. The sampled comparator copies' slot events come from `hS` itself (no separate
hypothesis):
`Σ_{u<T}(aPt − gT − (η/2)·VR) ≤ T·a₀ + Σ_{1≤j<D} Bt_{j−1}·nBadB_{j−1}·a_j + nBadB_{D−1}·c`.

**Tests (`Pool/P0226/Tests.lean`).** `trunc_unit` (truncation unit test), `trunc_needed` (negative control: past the
horizon the truncated loss is 0 while the loss is 1), and an `example` instantiating `actHyp_alg` on P0203's test
instance `parL` with P0212's ALG (`η = 1`, `L = 1`, `N = 2`, `G = 1`, `γ = 1`, `wE = 1/4`, `T = 2`): every non-event
hypothesis discharged, good events as hypotheses (joint satisfiability only).


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: Act.lean / actHyp_alg (Ψ, αT) and Run.lean / run_bound_alg (hf, hΛ)
Problem: The htrue constant Ψ = widV(T·Rm, Rm, Lc) + T·bmax is horizon-scale (≥ 2√(T·Rm·Lc) + T·bmax), and αT has a 2δT term. P0186 charges both per record (hf: ff m ≥ θ + R(2αT + …) + W m + Ψ) and per (b″) margin (hΛ). With BtHyp, hbig and hsmall this forces cc ≥ Ψ and aa(D-1) ≥ Ψ, so the per-run bound is at least about #bad·√(T·Rm·Lc) + (#records)·T·bmax. This weakens the bound polynomially relative to the interval-scale certificates the walk is designed for. The statements are correct, but the PR should state this limitation (horizon-scale htrue width and T·bmax per record) up front if it does not already. Whether the description does is checked in step 2.
Author (round 1): [concede] Right. PR.md now opens with a 'Horizon-scale constants (main limitation)' item. It states that Ψ = widV(T·Rm, Rm, Lc) + T·bmax and αT (containing (2L+1)·2δT/η) are horizon-scale, and that they are charged per record (hf) and as lower bounds on every margin (hΛ). Consequences stated: c, a(D−1) ≥ Ψ; the bound is ≳ #bad·2√(T·Rm·Lc) + #records·T·bmax; it is not informative at the √(nT) rate. The title also says so.
Reviewer A (round 1): resolved — The revised title now states 'HORIZON-SCALE constants Ψ and α charged per record (not informative at the √(nT) rate)'. The author reports that PR.md has an up-front limitation with the consequences. This is a description limitation, not a Lean defect, and stating it resolves it.
Reviewer B (round 1): resolved — The revised title flags the horizon-scale constants Ψ and α as charged per record and not informative at the √(nT) rate. The author's answer adds a main-limitation item with the consequences (c, a(D−1) ≥ Ψ; bound ≳ #bad·2√(T·Rm·Lc) + #records·T·bmax). The Lean is unchanged and correct, so disclosure resolves it.
Reviewer C (round 1): resolved — The revised title states 'HORIZON-SCALE constants Ψ and α charged per record (not informative at the √(nT) rate)'; this is a description limitation, not a Lean defect, and stating it resolves it.

### Issue A2 (reviewer A, severity minor)
Location: Tests.lean
Problem: Weak test coverage. run_bound_alg is never instantiated, so the joint satisfiability of its walk-shape hypotheses (hΛ' linking Λ' to the rule's margins P.Λ, hf, hfB, hbig, hsmall, hΛ, hw, and the grid copies cstar with hE/hthr/harm) is not exhibited. The actHyp_alg `example` concludes True and takes every good event as a hypothesis, so it shows nothing about whether they can hold. A positive control could use P0208's deterministic good event on parL (goodV_parL, L > T) for hS, and fits_parL for hfit.
Author (round 1): [concede] Conceded. I tried the suggested positive control, but P0208's goodV_parL/fits_parL are stated for parL, not withAlg parL (the coin types differ), so they do not apply directly. PR.md now states: run_bound_alg is not instantiated (its grid hypotheses force T ≤ 1 on parL), and the actHyp_alg example takes all good events and hbmax as free hypotheses, so no good path is exhibited.
Reviewer A (round 1): resolved — Conceded and stated: run_bound_alg is not instantiated, and the actHyp_alg example assumes the good events and hbmax. The reason given (P0208's parL facts are for parL, not withAlg parL, whose coin types differ) is plausible. With the limitation stated, a missing positive control is an acceptable minor gap.
Reviewer B (round 1): resolved — Conceded and disclosed: run_bound_alg is not instantiated and the example only checks the non-event hypotheses. The author's explanation is plausible: P0208's parL facts are for parL, not withAlg parL, whose coin type differs. An honest limitation is acceptable for a lemma PR.
Reviewer C (round 1): resolved — Conceded and stated as a limitation; the Lean statements are correct and the missing positive control of run_bound_alg is a minor coverage gap once disclosed. The reason given (P0208's parL facts are about parL, not withAlg parL) is plausible.

### Issue A3 (reviewer A, severity minor)
Location: PR.md (Limitations) / actHyp_alg Ψ, αT
Problem: Carried from step 1: the description gives Ψ's formula but does not say that Ψ = widV(T·Rm, Rm, Lc) + T·bmax and αT's 2δT(2L+1)/η term are horizon-scale constants. P0186's walk charges them per record (hf) and per (b″) margin (hΛ), so the resulting per-run bound is at least about #bad·2√(T·Rm·Lc) plus T·bmax per record. Suggest adding a limitation line: htrue is applied at horizon scale (one global constant), so the bound is weaker than an interval-scale version.
Author (round 1): [concede] Added, see A1: htrue is applied at horizon scale (one global constant), so the bound is weaker than an interval-scale version.
Reviewer A (round 1): resolved — Same as A1: the horizon-scale limitation is now stated in the title and in PR.md.
Reviewer B (round 1): resolved — Same as A1: the horizon-scale htrue constant is now stated as a limitation.
Reviewer C (round 1): resolved — Same limitation as A1, now stated (title).

### Issue A4 (reviewer A, severity minor)
Location: Tests.lean
Problem: Carried from step 1: run_bound_alg has no instance, so the joint satisfiability of its walk-shape hypotheses is not exhibited. The actHyp_alg example concludes True with all good events assumed. PR.md's 'joint satisfiability only' is accurate for the example; it could also mention that run_bound_alg is not instantiated.
Author (round 1): [concede] PR.md now says explicitly that run_bound_alg is not instantiated (see A2).
Reviewer A (round 1): resolved — Same as A2: PR.md now says that run_bound_alg is not instantiated.
Reviewer B (round 1): resolved — Same as A2: the absence of a run_bound_alg instance is stated in PR.md.
Reviewer C (round 1): resolved — Same as A2: the absence of a run_bound_alg instance is disclosed.

### Issue B1 (reviewer B, severity minor)
Location: Act.lean / actHyp_alg (constants Ψ and αT), Run.lean / run_bound_alg (hΛ, hf)
Problem: The instantiated ActHyp constants are horizon-scale: Ψ = widV(T·Rm, Rm, Lc) + T·bmax and αT contains (2L+1)·2δT/η. P0186's run_bound_mix charges Ψ (and α) to EVERY record (hf) and requires every rule margin Λ j n ≥ Ψ + α + … for every thread j and length n (hΛ). So the bound only holds with margins ≥ 2√(T·Rm·Lc) + T·bmax on all threads, and every record, including finest-thread ones, pays ≥ Ψ. P0224's interval htrue_run is length-scale (widV((b−a)Rm) + Σ biasR), but it is collapsed to the [0,T) value because ActHyp's htrue has a constant Ψ. The statement is correct, but this scale is a substantive limitation for the √(nT)/thread-rate bookkeeping (margins ≈ √(B_j/x_j) are what P0150 needs) and must be stated up front. Unless the description already does, it should also say that a length-dependent Ψ would need a change of P0186's interface.
Author (round 1): [concede] Stated up front (see A1). The text also says that a length-dependent Ψ (and α) would need a change of P0186's ActHyp interface, which this PR does not make. The margins ≈ √(B_j/x_j) of P0150 are not reachable here.
Reviewer A (round 1): resolved — The limitation, and the fact that a length-dependent Ψ would need a change of P0186's ActHyp interface, are now stated. The Lean is correct as stated.
Reviewer B (round 1): resolved — The limitation is now stated up front (and in the title), including that a length-dependent Ψ/α would require changing P0186's ActHyp interface and that P0150's margins ≈ √(B_j/x_j) are not reachable here. The statement remains correct.
Reviewer C (round 1): resolved — Horizon-scale Ψ/α, charged per record and lower-bounding every margin, and the need to change P0186's interface for a length-dependent Ψ are now stated; the Lean is correct.

### Issue B2 (reviewer B, severity minor)
Location: Tests.lean
Problem: run_bound_alg (the main per-run walk bound) is never instantiated. The only joint-satisfiability check is for actHyp_alg, with conclusion True and every event as a hypothesis. The walk-shape hypotheses (cstar grid copies, hT, hBt, hlay, hΛ', hf, hfB, hΛ, hw) have no non-degenerate instance; on parL they force T ≤ 1.
Author (round 1): [concede] See A2: limitation stated; no instance of run_bound_alg.
Reviewer A (round 1): resolved — Conceded and stated in PR.md (no instance of run_bound_alg; on parL the grid hypotheses force T ≤ 1).
Reviewer B (round 1): resolved — Disclosed as a limitation (no instance of run_bound_alg; on parL the grid forces T ≤ 1).
Reviewer C (round 1): resolved — Disclosed as a limitation (no instance of run_bound_alg).

### Issue B3 (reviewer B, severity minor)
Location: Run.lean / run_bound_alg (hgA)
Problem: hgA is identical to hS specialized to f := cstar j a, so it is a redundant hypothesis (harmless; it could be dropped to simplify the statement).
Author (round 1): [fixed] hgA removed from run_bound_alg; the sampled comparator copies now use hS (cstar j a) directly. PR.md mentions this.
Reviewer A (round 1): resolved — Verified in the current Run.lean: hgA is gone, and the sampled branch uses `fun _ => hS (cstar j a)` (line 160).
Reviewer B (round 1): resolved — Verified in the current Run.lean: hgA is gone and the sampled comparator copies use hS (cstar j a) (line 160).
Reviewer C (round 1): resolved — Verified in the current Run.lean: hgA is gone and the sampled branch uses `fun _ => hS (cstar j a)` (line 160).

### Issue B4 (reviewer B, severity minor)
Location: PR.md (limitations) / actHyp_alg, run_bound_alg
Problem: Add an explicit limitation. Ψ = widV(T·Rm, Rm, Lc) + T·bmax and αT (which contains 2(2L+1)δT/η) are horizon-scale constants. P0186's run_bound_mix charges them to every record (hf) and requires every margin Λ j n ≥ Ψ + α + … for all threads j and lengths n (hΛ). So the walk bound obtained here only holds with margins ≥ 2√(T·Rm·Lc) + T·bmax on all threads, including the finest. P0224's interval htrue_run is length-scale, but ActHyp's constant Ψ forces the [0,T) value; a length-dependent Ψ would need a change to P0186's interface. Readers planning the √(nT) bookkeeping need to know this.
Author (round 1): [concede] Added exactly this limitation (see A1/B1).
Reviewer A (round 1): resolved — Same limitation as B1; now stated.
Reviewer B (round 1): resolved — Same as B1: the limitation sentence was added as requested.
Reviewer C (round 1): resolved — Same limitation as B1, now stated.

### Issue B5 (reviewer B, severity minor)
Location: PR.md title
Problem: The title says every hypothesis is discharged 'except the good events and the walk-shape parameters'. The per-round bias bound hbmax (with bmax), the rounding bound hρr (δ) and T ≤ 2^L are further non-event hypotheses. The limitations section mentions hbmax; the title should mention it too, or say 'except the good events, the bias bound and the walk-shape parameters'.
Author (round 1): [fixed] Title now reads: discharged except the good events, the per-round bias bound bmax, the rounding bound δ (with T ≤ 2^L) and the walk-shape parameters. It also flags the horizon-scale constants.
Reviewer A (round 1): resolved — The current title lists the bias bound bmax, the rounding bound δ (with T ≤ 2^L) and the walk-shape parameters as undischarged. This matches run_bound_alg's hypothesis list.
Reviewer B (round 1): resolved — The current title lists the good events, the per-round bias bound bmax, the rounding bound δ with T ≤ 2^L, and the walk-shape parameters as the remaining hypotheses, and flags the horizon-scale constants.
Reviewer C (round 1): resolved — The current title lists the good events, the per-round bias bound bmax, the rounding bound δ (with T ≤ 2^L) and the walk-shape parameters as undischarged, matching run_bound_alg's hypotheses.

### Issue B6 (reviewer B, severity minor)
Location: Tests.lean
Problem: run_bound_alg (the main bound) has no instantiation. On parL the grid hypotheses force T ≤ 1, so a non-degenerate instance needs more copies (step 1).
Author (round 1): [concede] Same as B2/A2: stated in PR.md.
Reviewer A (round 1): resolved — Same as B2.
Reviewer B (round 1): resolved — Same as B2: disclosed.
Reviewer C (round 1): resolved — Same as B2.

### Issue B7 (reviewer B, severity minor)
Location: Run.lean / run_bound_alg (hgA)
Problem: hgA equals hS at f := cstar j a and is redundant (step 1).
Author (round 1): [fixed] Same as B3: hgA removed.
Reviewer A (round 1): resolved — Same as B3; verified.
Reviewer B (round 1): resolved — Same as B3: hgA removed (verified).
Reviewer C (round 1): resolved — Same as B3; verified.

### Issue C1 (reviewer C, severity minor)
Location: Pool/P0226/Tests.lean
Problem: No non-vacuity check of the main theorems with all hypotheses discharged. The only actHyp_alg test takes all six good events (hS, hB, hX, hXm, hA, hfit) as unproved hypotheses and concludes True; no path satisfying them is exhibited. run_bound_alg is not instantiated at all, so the joint satisfiability of its additional hypotheses (sortLay, cstar grid and arm conditions, forced-run events hgF/hfF, hΛ' together with hΛ, and P0186's shape conditions hf/hfB/hbig/hsmall/hw) is not tested.
Author (round 1): [concede] Stated in PR.md's Limitations: the actHyp_alg example takes the six good events and hbmax as hypotheses and concludes True, and run_bound_alg is not instantiated (see A2 for why P0208's parL facts do not apply).
Reviewer A (round 1): resolved — The test gap is stated honestly in PR.md. The Lean statements are correct and the gap is minor.
Reviewer B (round 1): resolved — Disclosed in the limitations: the example assumes the six good events and hbmax and concludes True, and run_bound_alg is not instantiated. For a lemma PR whose hypotheses are each satisfiable by hand, an honest statement of the missing joint instance is enough.
Reviewer C (round 1): resolved — My issue: the test gap (good events and hbmax assumed in the actHyp_alg example; run_bound_alg not instantiated) is now disclosed in the limitations. Minor gap, honestly stated.

### Issue C2 (reviewer C, severity minor)
Location: Pool/P0226/Act.lean / actHyp_alg (Ψ, α) and Run.lean / run_bound_alg (hf, hΛ)
Problem: The instantiated constants are horizon-scale and length-independent: Ψ = widV(T·Rm, Rm, Lc) + T·bmax (P0224's interval form widV((s'−s)·Rm, …) + Σ_[s,s') bias is weakened to the [0,T) constant) and αT contains 2δT/η. Through hf and hΛ they are charged on every record and are lower bounds on every rule margin Λ'. This is forced by P0186's constant-Ψ interface, but it means the per-run bound is only as good as T·aa0 ≥ T·Ψ/Bt0, which for Bt0 = B_min = √(T/n) and Ψ ≈ √(T·Lc/wE) is of order T·√(n·Lc/wE), i.e. not informative at the intended rate unless Ψ is much smaller. The statement is correct; the limitation should be stated if the description presents this as the ALG term's discharge.
Author (round 1): [concede] Stated up front, including the T·a₀ ≥ T·Ψ/Bt0 ≈ T·√(n·Lc/wE)·(1+1/(Nγ)) estimate for Bt0 = B_min = √(T/n). This PR is a discharge of P0186's hypotheses at horizon scale, not an informative ALG-term bound.
Reviewer A (round 1): resolved — The horizon-scale, length-independent constants, and the resulting non-informativeness at the intended rate, are now stated in the title and in the limitations.
Reviewer B (round 1): resolved — Conceded with the quantitative estimate T·a₀ ≥ T·Ψ/Bt0 stated; the description now presents this as a horizon-scale discharge of P0186's hypotheses, not an informative ALG-term bound. No overclaim remains.
Reviewer C (round 1): resolved — My issue: the title now states that Ψ and α are horizon-scale and charged per record, and that the bound is not informative at the √(nT) rate; the author reports the T·a₀ ≥ T·Ψ/Bt0 estimate in the limitations. The PR no longer presents itself as an informative ALG-term bound.

### Issue C3 (reviewer C, severity minor)
Location: Pool/P0226/Tests.lean
Problem: No non-vacuity check with all hypotheses discharged: the actHyp_alg example takes the six good events as free hypotheses and concludes True (no good path exhibited, as the description says: joint satisfiability of the non-event hypotheses only); run_bound_alg is never instantiated, so the joint satisfiability of its extra hypotheses (sortLay, cstar grid/arm, forced-run events, hΛ' with hΛ, hf/hfB/hbig/hsmall/hw) is not tested.
Author (round 1): [concede] See C1.
Reviewer A (round 1): resolved — Same as C1.
Reviewer B (round 1): resolved — Same as C1.
Reviewer C (round 1): resolved — Same as C1.

### Issue C4 (reviewer C, severity minor)
Location: PR.md Limitations (Ψ, αT) / run_bound_alg's hf and hΛ
Problem: The description should state that the instantiated constants are horizon-scale and length-independent (Ψ = widV(T·Rm,Rm,Lc)+T·bmax replaces P0224's interval form; αT contains 2δT/η), forced by P0186's constant-Ψ interface, and that through hf/hΛ they are paid on every record and are lower bounds on every rule margin. With Bt0 = B_min = √(T/n) the term T·a₀ ≥ T·Ψ/Bt0 is of order T·√(n·Lc/wE)·(1+1/(Nγ)), so the walk bound is not informative at the intended rate without a smaller Ψ. Not a defect of the Lean; a missing limitation.
Author (round 1): [concede] Added (see A1/C2): horizon-scale and length-independent constants, forced by P0186's constant-Ψ interface, paid on every record and lower-bounding every margin; not informative at the intended rate without a smaller Ψ.
Reviewer A (round 1): resolved — Same as C2: the limitation is added to the description.
Reviewer B (round 1): resolved — Same as C2: the limitation is added and the title says the result is not informative at the intended rate.
Reviewer C (round 1): resolved — Same as C2: limitation added to the description and title.


## Panel 1 (first): final votes
- Reviewer A: accept — The Lean statements are correct and mean what the revised title and limitations say. P0186's ActHyp and run_bound_mix hypotheses are discharged on the stated good events, with sound truncation past T. All issues were minor description or test-coverage points. They are now resolved: the horizon-scale constants and the missing run_bound_alg instance are disclosed, the title lists bmax, δ and the walk-shape hypotheses, and the redundant hgA is removed (verified in Run.lean). No evidence of a defect was raised.
- Reviewer B: accept — The Lean statements are correct and mean what the revised description says. ActHyp is instantiated field by field from the merged results, and truncation at T is sound. All issues were about disclosure or redundancy. The revision fixes them: the title lists every undischarged hypothesis and flags the horizon-scale Ψ/α, the limitations state the missing instances, and hgA is removed (verified in Run.lean). No valid evidence of a defect exists.
- Reviewer C: accept — The Lean correctly instantiates P0186's ActHyp and run_bound_mix for P0194's process with P0212's ALG; truncation at T is sound and the conclusion sums over [0,T). All issues were minor description/coverage points. The title and limitations now state the horizon-scale constants, the remaining hypotheses (good events, bmax, δ, walk shape) and the missing run_bound_alg instance, and the redundant hgA was removed (verified at Run.lean line 160). No defect remains.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands