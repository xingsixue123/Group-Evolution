# P0251: lemma — For the ENTRY-ORDER layout (lay = sortLay sl) only, and under P0185's slot condition that EVERY thread block holds P0109's bound on ALL members (total slots ≈ D × the member bound, no per-thread saving), the fit-failure probability inside P0234's badTerm / P0246's badTermP, averaged over the sampling/filter arrays, is at most P0221's overflow bound T·D·δs + T·D·(Lf+1)·K·delta (per-thread Fits from P0185's GoodAD)

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: For the ENTRY-ORDER layout (lay = sortLay sl) only, and under P0185's slot condition that EVERY thread block holds P0109's bound on ALL members (total slots ≈ D × the member bound, no per-thread saving), the fit-failure probability inside P0234's badTerm / P0246's badTermP, averaged over the sampling/filter arrays, is at most P0221's overflow bound T·D·δs + T·D·(Lf+1)·K·delta (per-thread Fits from P0185's GoodAD)
tags: overflow, pool-size, assembly, threads, upper-bound
depends: P0221, P0185, P0217, P0176

**What.** P0234's `badTerm` and P0246's `badTermP` (the failure part of the probing term) contain
`P_rc(some thread does not fit before T)`, with P0176's per-thread `Fits` (block members ≤ `sl j`). This is not
P0217's `ovf`, which is about total members ≤ `Ns`. P0221 bounded only `E_arr[ovf]`. Here the same argument bounds
the array average of the per-thread fit failure. That discharges the first summand of `E_arr[badTermP]` with the
same failure probability as the overflow term.

**Proved.**
- `Pool.P0251.fits_of_goodAD`: entry-order layout (`lay = sortLay sl`). If P0185's `GoodAD` holds for the run with
  P0207's prefix rule and slot coins (horizon `T`), then every thread fits at every round before `T`. It is stated on
  P0194's start pools `sp m.P (sh ℓ) (extR m.P rc₀ rc) (ωsC arr) (φC arr) t`, exactly the form in
  `badTerm`/`badTermP`. Proof: `GoodAD.1` gives `blockMem + 1 ≤ sl j`, and P0221's `sp_eq_sort` identifies the pools.
- `Pool.P0251.sum_notFits_le`: under P0221's `sum_ovf_le` hypotheses (minus `Σ_j sl_j ≤ Ns`, which is not needed
  here),
  `Σ_arr wtv(arr)·Σ_ω pw(ω)·[¬ ∀ t < T, Fits(…)] ≤ T·D·δs + T·D·(Lf+1)·K·delta`.

**Limitations.**
- **Entry-order layout only.** Both `fits_of_goodAD` and `sum_notFits_le` assume `hlay : m.P.lay = sortLay m.P.sl`
  (inherited from P0221/P0185's `GoodAD`). The consumers P0234's `regret_le_absorbed` and P0246's `regret_le_absorbedP`
  hold for any `LayOK` layout, so the combined bound holds only for entry-order instances; the consumer must add `hlay`.
- **No per-thread saving in slots.** `sum_notFits_le` inherits P0185's `hsl`: every thread block needs at least
  `D·((s0 + D·Lv·S') + (Lv−1)·S') + D·s0 + 1` slots, i.e. room for P0109's bound on all members of ALL threads. So
  `Σ_j sl_j` is about `D` times the global member bound, and the probing cost, which scales with `Σ_j sl_j` (e.g. the
  multiplier `κ = (Σ_j sl_j)(Σ_j x_j)` of P0234), pays that factor. This is P0185's conceded limitation, now
  propagated into `badTerm`/`badTermP`.
- No parameter choice. The right-hand side is P0185/P0109's failure probability, small only for
P0221's intended parameters. This PR does not combine the bound with P0246's `regret_le_absorbedP`. The concentration
and `AlgOK` parts of `badTermP` are untouched (P0233's `prob_not_algOK` bounds the latter for P0212's ALG).

**Tests (`Pool.P0251.Tests`).**
- `fits_mB`: on P0221's instance `mB`, with P0221's `GoodAD` witness, every thread fits on every run.
- `sum_notFits_le` instantiated on `mB` at horizon `2`, with every hypothesis discharged (satisfiability only).
- `not_fits_toy`: one thread with `0` slots and a hand-made nonempty start-pool family does not fit, so P0176's
  `Fits` is a nontrivial predicate. This is NOT an instance of P0194's `sp` along a run; it does not show that the
  bounded event fails for the process.


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: Fits.lean / sum_notFits_le, hypothesis hsl
Problem: The bound needs P0185's hsl: EVERY thread block must have at least D·((s0+D·Lv·S')+(Lv−1)·S')+D·s0+1 slots, i.e. room for P0109's bound on all members of all threads. For a design with thread-sized slot blocks (the point of per-thread rates), this makes Σ_j sl_j about D times the global member bound, and the slot rates x_j, which multiply probing cost by Σ_j sl_j, pay that factor. The statement is correct as written; the limitation must be stated up front in the description (it is P0185's conceded limitation, now propagated into P0234/P0246's badTerm).
Author (round 1): [concede] Correct. sum_notFits_le inherits P0185's hsl (every thread block holds P0109's bound on all members of all threads). The title now names this restriction, and a Limitations bullet states the consequences: Σ_j sl_j ≈ D × the global member bound, no per-thread saving, and probing cost scaling with Σ_j sl_j (e.g. κ in P0234) pays that factor.
Reviewer A (round 1): resolved — The revised title states the hsl restriction up front: 'under P0185's slot condition that EVERY thread block holds P0109's bound on ALL members (total slots ≈ D × the member bound, no per-thread saving)'. The Lean was unchanged and was already correct.
Reviewer B (round 1): resolved — The revised title states P0185's hsl condition up front (every thread block holds P0109's bound on all members, total slots ≈ D × the member bound). The Lean was already correct; this was disclosure only.
Reviewer C (round 1): resolved — The revised title states the hsl restriction up front (every thread block holds P0109's bound on all members, total slots ≈ D × the member bound). The Lean was already correct; this was a disclosure issue.

### Issue A2 (reviewer A, severity minor)
Location: PR.md, Limitations / sum_notFits_le hypothesis hsl
Problem: The description says only 'under P0221's sum_ovf_le hypotheses'. It does not state that these include P0185's hsl: every thread block must hold P0109's bound on ALL members. P0185 concedes this as a limitation (no per-thread saving, total slots ≈ D × the member bound). For a per-thread fit bound, which is this PR's point, this is the relevant limitation and should be named.
Author (round 1): [concede] Same fix as A1: the Limitations section now names hsl explicitly and says it is P0185's conceded limitation propagated into badTerm/badTermP.
Reviewer A (round 1): resolved — Same fix as A1: the restriction is now in the title, and the author says a Limitations bullet names it as P0185's conceded limitation.
Reviewer B (round 1): resolved — Same fix as A1: the hsl restriction is now named in the title, the strongest place for it.
Reviewer C (round 1): resolved — Same as A1: the restriction is named in the title, which is the strongest place for it; the author reports a matching Limitations bullet.

### Issue B1 (reviewer B, severity minor)
Location: PR.md title and Limitations / Pool.P0251.sum_notFits_le
Problem: sum_notFits_le (not only fits_of_goodAD) requires hlay : m.P.lay = sortLay m.P.sl. The title and the 'What' paragraph say the fit failure inside badTerm/badTermP is bounded, without this restriction. The Limitations section does not list it either; it is mentioned only in the fits_of_goodAD bullet. The bound applies only to entry-order-layout instances of badTerm/badTermP. This should be named in the title or first lines and in Limitations.
Author (round 1): [concede] The title now begins with 'For the ENTRY-ORDER layout (lay = sortLay sl) only'. Limitations has a bullet saying both theorems assume hlay, so the bound covers only entry-order instances of badTerm/badTermP.
Reviewer A (round 1): resolved — The title now begins 'For the ENTRY-ORDER layout (lay = sortLay sl) only', which matches the hypothesis hlay of both theorems in the gate report.
Reviewer B (round 1): resolved — The title now begins 'For the ENTRY-ORDER layout (lay = sortLay sl) only', which matches hypothesis hlay of both theorems in the current gate report. This was my issue, and the title fix is sufficient.
Reviewer C (round 1): resolved — The title now begins 'For the ENTRY-ORDER layout (lay = sortLay sl) only', matching hlay of both theorems in the current gate report.

### Issue C1 (reviewer C, severity minor)
Location: Tests.lean / not_fits_toy (docstring: 'so the fit event bounded here is not automatic')
Problem: The negative control shows that P0176.Fits fails for a hand-made start-pool family `fun _ _ => {0}` with sl ≡ 0, not for P0194's `sp` along a run. So it does not show that the event inside sum_notFits_le can fail for the process. Suggest rewording to 'Fits is a nontrivial predicate' or giving an instance of the process whose pool does not fit.
Author (round 1): [fixed] Docstring reworded: not_fits_toy shows that P0176's Fits is a nontrivial predicate on a hand-made start-pool family, and it says explicitly that this family is not P0194's sp along a run.
Reviewer A (round 1): resolved — Checked Tests.lean: the not_fits_toy docstring now says that Fits is a nontrivial predicate on a hand-made family, and that the family is not P0194's sp along a run.
Reviewer B (round 1): resolved — Checked Tests.lean: the not_fits_toy docstring now says Fits is a nontrivial predicate on a hand-made family that is not P0194's sp along a run.
Reviewer C (round 1): resolved — Checked Tests.lean: the not_fits_toy docstring now says Fits is a nontrivial predicate on a hand-made family and that this family is not P0194's sp along a run.

### Issue C2 (reviewer C, severity minor)
Location: Fits.lean / sum_notFits_le (hypothesis hlay)
Problem: The bound needs the entry-order layout m.P.lay = sortLay m.P.sl (inherited from P0221/P0185's GoodAD), while P0234.regret_le_absorbed and P0246's badTermP are stated for any LayOK layout. The consumer must add this hypothesis. This is fine if the description names it as a limitation; check in step 2.
Author (round 1): [concede] Named in the title and in a Limitations bullet. The consumers (P0234's regret_le_absorbed, P0246's badTermP) hold for any LayOK layout, so the combined bound is only for entry-order instances and the consumer must add hlay.
Reviewer A (round 1): resolved — The entry-order restriction is in the title and in Limitations, so a consumer of P0234/P0246's LayOK statements sees that hlay must be added.
Reviewer B (round 1): resolved — The entry-order restriction is in the title, so a consumer of P0234/P0246's LayOK statements sees that hlay must be added.
Reviewer C (round 1): resolved — The entry-order restriction is in the title, so a consumer of P0234/P0246's LayOK statements sees that hlay must be added.

### Issue C3 (reviewer C, severity minor)
Location: PR.md Limitations / title
Problem: The entry-order layout hypothesis (lay = sortLay sl) is a restriction relative to the consumers P0234.regret_le_absorbed and P0246's regret_le_absorbedP, which hold for any LayOK layout. It appears in the fits_of_goodAD bullet but not in Limitations; a reader combining the pieces may miss that the combined bound is only for the entry-order layout. Add one Limitations line.
Author (round 1): [concede] Limitations line added (entry-order layout only, relative to the LayOK consumers); the title also states it.
Reviewer A (round 1): resolved — Same fix as B1/C2: the title names the entry-order-only restriction.
Reviewer B (round 1): resolved — Same fix as B1/C2: the title names the entry-order-only restriction.
Reviewer C (round 1): resolved — Same fix: the title names the entry-order-only restriction.

### Issue C4 (reviewer C, severity minor)
Location: PR.md Tests bullet 'not_fits_toy … so the event is a real constraint' / Tests.lean
Problem: As in step 1: the control is on a hand-made pool family, not on P0194's sp along a run, so it shows Fits is a nontrivial predicate, not that the bounded event can fail for the process. Wording only.
Author (round 1): [fixed] The Tests bullet in PR.md is reworded the same way as C1: Fits is nontrivial; this is not an instance of the process and does not show that the bounded event fails for the process.
Reviewer A (round 1): resolved — Wording only. The code docstring is fixed (checked), and the author reports the matching PR.md Tests bullet change. No mathematical claim depends on it.
Reviewer B (round 1): resolved — Wording only. The code docstring is fixed (checked); no mathematical claim depends on the PR.md Tests bullet.
Reviewer C (round 1): resolved — Wording only; the code docstring is fixed (checked) and the author reports the matching PR.md Tests bullet. No mathematical claim depends on it.


## Panel 1 (first): final votes
- Reviewer A: accept — The Lean is correct and unchanged. fits_of_goodAD and sum_notFits_le bound exactly the fit-failure summand of P0234's badTerm and P0246's badTermP, averaged over the arrays, by P0221's overflow bound. All issues were disclosure or wording, and the revised title now states both restrictions (entry-order layout only, and P0185's hsl). No evidence of a defect was filed.
- Reviewer B: accept — Both theorems are correct and say what the revised title says. sum_notFits_le bounds exactly the per-thread fit-failure summand of badTerm/badTermP, averaged over the machine's arrays, by P0221's GoodAD failure probability. The two inherited restrictions (entry-order layout, P0185's hsl slot condition) are now stated in the title, and the negative-control wording is corrected. All issues were disclosure or wording issues, and all are resolved; no evidence of a defect was raised.
- Reviewer C: accept — sum_notFits_le bounds exactly the first summand of P0234's badTerm / P0246's badTermP (checked by unfolding in Scratch/Chk251.lean), averaged over the arrays, by P0221's overflow bound; fits_of_goodAD is a correct, non-vacuous use of GoodAD's free-slot conjunct. Both restrictions (entry-order layout, P0185's hsl with all members per thread block) are now in the title, and the negative control's docstring no longer overclaims. No defect remains.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands