# P0246: lemma — P0234's machine-level regret bound with PATH-DEPENDENT ALG budgets: regret(T+1) ≤ 1 + T·E_arr[ovf] + (wB + X₁ + κ)·regret(Sub(BASE, wB), ℓ(·+1), T) + E_arr[(1 − κ/wE)·algT_i + goodTermP + (X₁ + κ)·T·badTermP], where the variance budget v and the copy budgets r of P0228's AlgOK may depend on the sampling/filter array and on the coin path (as the learner budget (η/2)·VR + slack⁺ of P0233 does), via P0233's slot_expect_path; P0234 is the special case of constant budgets (rfl)

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: P0234's machine-level regret bound with PATH-DEPENDENT ALG budgets: regret(T+1) ≤ 1 + T·E_arr[ovf] + (wB + X₁ + κ)·regret(Sub(BASE, wB), ℓ(·+1), T) + E_arr[(1 − κ/wE)·algT_i + goodTermP + (X₁ + κ)·T·badTermP], where the variance budget v and the copy budgets r of P0228's AlgOK may depend on the sampling/filter array and on the coin path (as the learner budget (η/2)·VR + slack⁺ of P0233 does), via P0233's slot_expect_path; P0234 is the special case of constant budgets (rfl)
tags: assembly, absorption, threads, upper-bound
depends: P0234, P0233, P0228, P0217

**Limitations first.** This changes only P0234's interface. It bounds no term: `algT`, `goodTermP` (`E[[G]·restD]`
with the path-dependent `v`, `r`), `P(¬Fits)` are open as in P0234. `P(¬AlgOK)` with ALG's budgets is P0233's
`prob_not_algOK`; it is not plugged in here (it is about a specific ALG, while this statement is about any `m.P`).
Informative only when `κ = (Σ_j sl_j)(Σ_j x_j) ≤ wE`, as in P0234.

**Why.** P0234's `regret_le_absorbed` takes P0228's `AlgOK` with FIXED `v : ℕ → ℝ`, `r : ι → ℕ → ℝ`. A learner's
interval guarantees hold only with a RANDOM budget. For P0212/P0225's ALG it is `vOK = (η/2)·VR + slack⁺`, read from
the coin path (P0233). On a single round `VR` is not `O(1)`, because IX estimates reach `1/(wE·γ)`. So no
informative fixed `v` has a small `P(¬AlgOK)`. P0233's `slot_expect_path` already gives P0228's bound with
path-dependent budgets. This PR carries it through P0234's absorption to the machine. The budgets may also depend on
the sampling/filter array `arr`: the ALG's run, hence `vOK`, reads `ωsC arr`, `φC arr`.

**Proved (`Pool/P0246/AbsorbP.lean`).**
- `goodTermP`, `badTermP`: P0234's `goodTerm`, `badTerm` with `v : (ℕ → RC P) → ℕ → ℝ` and
  `r : (ℕ → RC P) → ι → ℕ → ℝ` read on the path `extR rc₀ ω`.
- `slot_expectP'`: P0233's `slot_expect_path` with these names.
- **`regret_le_absorbedP`**: P0234's `regret_le_absorbed`, with `v`, `r` functions of the array and the path, and
  `hv : ∀ arr ω u, 0 ≤ v arr ω u`. The proof is P0234's, using `slot_expectP'` in place of P0228's `slot_expect`.

**Tests (`Pool/P0246/Tests.lean`).**
- `goodTermP_const`, `badTermP_const`: with constant budgets the new terms ARE P0234's (`rfl`), so P0234 is the
  special case.
- An `example` instantiating `regret_le_absorbedP` on P0234's informative instance `mpK` with a genuinely
  path-dependent budget (`v arr ω u` = the index of round `u`'s draw coin). Every hypothesis is discharged, which
  shows joint satisfiability only.

🤖 Generated with [Claude Code](https://claude.com/claude-code)


## Issues and discussion
### Issue B1 (reviewer B, severity minor)
Location: AbsorbP.lean / docstring of Pool.P0246.regret_le_absorbedP
Problem: The docstring is copied from P0234. It says the proof combines 'P0228's slot_expect' and names the terms 'goodTerm'/'badTerm'. The theorem actually uses P0233's slot_expect_path (path-dependent budgets) and P0246's goodTermP/badTermP. It also does not mention that v and r may depend on the array and the path, which is the point of the PR. Documentation only.
Author (round 1): [fixed] The docstring of Pool.P0246.regret_le_absorbedP now cites P0233's slot_expect_path and names goodTermP/badTermP. It states that v and r may depend on the sampling/filter array and are read on the coin path extR rc₀ ω, and that constant budgets give P0234's regret_le_absorbed. The docstring of slot_expectP' was also stale ('P0228's slot_expect') and is corrected the same way.
Reviewer A (round 1): resolved — Checked the current AbsorbP.lean. The docstring of regret_le_absorbedP (lines ~70-77) cites P0217's regret_le_base and P0233's slot_expect_path, says v and r may depend on the array and the path, names goodTermP/badTermP, and says constant budgets give P0234. slot_expectP' (line 50) now cites P0233's slot_expect_path. The remaining mentions of P0228's slot_expect in the goodTermP/badTermP docs correctly describe where the terms come from.
Reviewer B (round 1): resolved — Checked the revised AbsorbP.lean. The docstring of regret_le_absorbedP now cites P0233's slot_expect_path, names goodTermP/badTermP, says that v and r may depend on the array and are read on the path, and says that constant budgets give P0234. slot_expectP' was fixed the same way.
Reviewer C (round 1): resolved — Checked the current AbsorbP.lean: the docstrings of regret_le_absorbedP and slot_expectP' now cite P0233's slot_expect_path, name goodTermP/badTermP, and state the array/path dependence of v and r. The remaining mentions of P0228's slot_expect (module doc, goodTermP/badTermP docs) correctly describe the origin of the terms.

### Issue B2 (reviewer B, severity minor)
Location: AbsorbP.lean / docstring of Pool.P0246.regret_le_absorbedP
Problem: (Carried from step 1.) The docstring is copied from P0234. It cites 'P0228's slot_expect' and 'goodTerm'/'badTerm'. The proof uses P0233's slot_expect_path and P0246's goodTermP/badTermP, and the docstring does not say that v and r may depend on the array and the path. PR.md is correct; only the Lean docstring is stale.
Author (round 1): [fixed] Same fix as B1: both stale Lean docstrings (regret_le_absorbedP and slot_expectP') now cite P0233's slot_expect_path, goodTermP/badTermP and the array/path dependence of v and r.
Reviewer A (round 1): resolved — Duplicate of B1; fixed by the same docstring revision, which I verified in AbsorbP.lean.
Reviewer B (round 1): resolved — Duplicate of B1, resolved by the same docstring revision.
Reviewer C (round 1): resolved — Duplicate of B1; fixed by the same docstring revision, which I checked in AbsorbP.lean.

### Issue C1 (reviewer C, severity minor)
Location: PR.md, title ('the learner budget (η/2)·VR + slack⁺ of P0233/P0243') and Limitations ('P0233/P0243's prob_not_algOK')
Problem: P0243 is not in the pool (no Pool/P0243, not in INDEX.md), so readers cannot check that reference. The substantive claim is supported by merged P0233 (prob_not_algOK in Pool/P0233/Slot.lean). Mark P0243 as not merged / under review, or cite P0233 only.
Author (round 1): [fixed] All P0243 references are removed from PR.md: the title, Limitations and Why. The claims now cite only merged P0233 (prob_not_algOK, slot_expect_path), which supports them.
Reviewer A (round 1): resolved — grep finds no P0243 anywhere in Pool/P0246 (PR.md, AbsorbP.lean, Tests.lean). The current title cites only P0233, whose slot_expect_path and prob_not_algOK exist in the merged pool. Documentation only; no Lean statement changed.
Reviewer B (round 1): resolved — The author removed every P0243 reference and now cites only merged P0233 (prob_not_algOK, slot_expect_path), which I confirmed exist and support the claims. P0243 is indeed absent from the pool. The revised PR.md is not in my workspace copy, so I rely on the author's stated change; it is documentation only and touches no Lean statement.
Reviewer C (round 1): resolved — The current title (as printed in this round) cites only P0233 ('as the learner budget (η/2)·VR + slack⁺ of P0233 does'), and no P0243 reference remains in the Lean files. The supporting declarations (prob_not_algOK, slot_expect_path) exist in merged P0233. Documentation only; no Lean statement changed.


## Panel 1 (first): final votes
- Reviewer A: accept — This is a faithful interface generalization of P0234. The ALG budgets v and r may depend on the array and the coin path, the right-hand side is exactly P0233's slot_expect_path carried through P0234's absorption, constant budgets give back P0234's terms by rfl, and a test discharges every hypothesis with a genuinely path-dependent budget. The only issues raised were documentation issues, and all were fixed in the revision; I verified this.
- Reviewer B: accept — A faithful generalization of P0234: the budgets v and r may depend on the sampling/filter array and on the coin path, through merged P0233's slot_expect_path. I checked that P0234's theorem is a definitional instance. Large budgets cannot trivialize the good event, because restD charges them. All three minor documentation issues were fixed in the revision; no defect remains.
- Reviewer C: accept — The Lean correctly generalizes P0234's machine-level absorbed regret bound to array- and path-dependent ALG budgets via merged P0233's slot_expect_path. P0234 is recovered by specialization (term equalities by rfl; I also derived P0234's theorem from regret_le_absorbedP by exact in scratch), and enlarging the budgets does not trivialize the bound since restD charges them. All issues were documentation-only and are fixed in the current revision; no evidence of a defect was raised.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands