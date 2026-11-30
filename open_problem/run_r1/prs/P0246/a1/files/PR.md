type: lemma
title: P0234's machine-level regret bound with PATH-DEPENDENT ALG budgets: regret(T+1) ≤ 1 + T·E_arr[ovf] + (wB + X₁ + κ)·regret(Sub(BASE, wB), ℓ(·+1), T) + E_arr[(1 − κ/wE)·algT_i + goodTermP + (X₁ + κ)·T·badTermP], where the variance budget v and the copy budgets r of P0228's AlgOK may depend on the sampling/filter array and on the coin path (as the learner budget (η/2)·VR + slack⁺ of P0233/P0243 does), via P0233's slot_expect_path; P0234 is the special case of constant budgets (rfl)
tags: assembly, absorption, threads, upper-bound
depends: P0234, P0233, P0228, P0217

**Limitations first.** This changes only P0234's interface. It bounds no term: `algT`, `goodTermP` (`E[[G]·restD]`
with the path-dependent `v`, `r`), `P(¬Fits)` are open as in P0234. `P(¬AlgOK)` with ALG's budgets is P0233/P0243's
`prob_not_algOK`; it is not plugged in here (it is about a specific ALG, while this statement is about any `m.P`).
Informative only when `κ = (Σ_j sl_j)(Σ_j x_j) ≤ wE`, as in P0234.

**Why.** P0234's `regret_le_absorbed` takes P0228's `AlgOK` with FIXED `v : ℕ → ℝ`, `r : ι → ℕ → ℝ`. A learner's
interval guarantees hold only with a RANDOM budget. For P0212/P0225's ALG it is `vOK = (η/2)·VR + slack⁺`, read from
the coin path (P0233, P0243). On a single round `VR` is not `O(1)`, because IX estimates reach `1/(wE·γ)`. So no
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
