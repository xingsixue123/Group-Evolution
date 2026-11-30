type: lemma
title: ALG's term of the FINITE-TWIN machine averaged over the sampling/filter array (P0262's F4, last step): E_arr[algT(mTwin M0 …)] ≤ P0279's algT_arr_age bound for the self-rounding ALG (ρG := ρStar, δ := ε, loss sh ℓ, Lf := M0.Lf, ps := M0.ps, q := M0.q) + M0.P.wE·T·E_arr[ovf], in the array-average form P0246/P0258's machine bound uses
tags: assembly, expectation, design-z, finite-state, upper-bound
depends: P0279, P0245, P0236, P0225, P0217, P0116, P0091, P0048

**Limitations first.**
- **A corollary, no new estimate.** `Pool.P0281.algT_arr_twin` averages P0245's per-array comparison `algT_twin_le` over
  the arrays. That comparison says: the twin machine's ALG term ≤ the self-rounding ALG's term (P0234's `algTerm` for
  P0236's `PG = withAlgG … ρStar`, loss `sh ℓ`) + `wE·T·ovf`. The averaged self-rounding term is then bounded by P0279's
  `algT_arr_age`.
- **The overflow average `E_arr[ovf]` is left as a named term.** It is bounded by P0221 (P0262's F2). That bound is not
  composed here.
- **Nothing is evaluated for a concrete parameter family** (P0262's F7). The hypotheses are those of `algT_arr_age`
  with `P := M0.P`, `ρG := ρStar`, `δ := ε`, `ℓ := sh ℓ`, `Lf := M0.Lf`, `ps := M0.ps`, `q := M0.q`, plus P0245's
  twin hypotheses: `0 < ε`, the twin's `IsLaw` and `T ≤ KM`. The hypotheses `δ ≥ 0` and `|ρG| ≤ δ` are discharged
  by P0225's `abs_ρStar_le`. `0 < Lv`, `lev + 1 < Lv` and `0 < G` are derived. The real variable P0279 calls `M0`
  (the merge constant) is renamed `Mr`, because `M0` here is the machine parameter `MPar`.
- **Not F6.** `badTermP` and `P(¬AlgOK)` for the twin are P0277's (merged). This PR is only about P0217's `algT`.

**What it gives.** For P0245's `mTwin M0 η ε L N G γ wE KM`, with the array weights `wtv (pC M0.ps M0.q)` over
P0116's arrays (exactly the weights and array type in P0258's `regret_le_absorbedP2` and P0246's
`regret_le_absorbedP`):
`Σ_arr w(arr)·algT(mTwin, T, ℓ, rc₀, i, arr) ≤ [P0279's right-hand side at the substitutions above] + M0.P.wE·T·Σ_arr w(arr)·ovf(mTwin, T, ℓ, rc₀, arr)`.
With this, the ALG term of P0262's chain (F4) is bounded on the finite-state machine itself, for the age-restricted
margins (e.g. P0275's `margP`).

**Tests (Tests.lean).** `Pool.P0281.Tests.wtv_sum_one` and `wtv_nonneg`: the weights on the left-hand side are a
probability distribution on the arrays, so the left-hand side is an average.
