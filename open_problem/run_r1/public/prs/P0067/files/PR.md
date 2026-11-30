type: lemma
title: Subsampling fixed-horizon learners: regret(Sub A γ) ≤ (1/γ)(ρ + T(1+γ)^T/2^(H+1)) when A has regret ≤ ρ on all prefixes m ≤ H (binomial tail, no anytime hypothesis); P0018's EXP3 prefix regret; subsampled EXP3 with regret ≤ (1/γ)((3/2)√((1+log n)(2n+1)(H+1)) + 1/2 + Te^{-x}) when 2(γT+x) ≤ H+1 (≈ O(√((1+log n)nT/γ)) only for H+1 ≈ 2(γT+x) and x = O(γT))
tags: boosting, subsampling, infrastructure, upper-bound
depends: P0055, P0018, P0012

**Limitations first.** Infrastructure only, no new rate. EXP3 has n·log T memory, so the subsampled EXP3 instance is
a non-vacuous example and test of the device, not a polylog-memory learner.

**Why.** P0055's square-root corollary `regret_Sub_le_sqrt` needs an *anytime* bound `R_A(m) ≤ c√m` for every
`m ≤ T`. Its review noted that no merged machine has such a bound (P0016/P0018 are tuned to a horizon). This PR
removes the need. A learner tuned for horizon `H` with regret `≤ ρ` on every prefix `m ≤ H` suffices, plus the trivial
bound `regret ≤ m` (P0001's `regret_le`) beyond `H`, and an exponential tail of the number of learning rounds
`cnt ~ Binomial(T, γ)`. Recursive learners in the boosting notes (P0020/P0043) are naturally fixed-horizon, so this is
the form in which P0055 is likely to be used.

**Proved** (`Pool/P0067/SubFixed.lean`; P0055's flag tuples `F : Fin T → Bool`, weight `wt γ F`,
`cnt (ext F) T` = number of `true` flags):
- `Pool.P0067.cnt_congr`: `cnt f t` depends only on `f` below `t`.
- `Pool.P0067.sum_wt_two_pow`: `Σ_F wt γ F · 2^{cnt (ext F) T} = (1 + γ)^T`.
- `Pool.P0067.sum_wt_cnt_gt`: `Σ_F wt γ F · 1[H < cnt (ext F) T] ≤ (1 + γ)^T / 2^(H+1)`.
- `Pool.P0067.tail_le_exp`: if `2(γT + x) ≤ H + 1` (and `γ ≥ 0`) then `(1 + γ)^T / 2^(H+1) ≤ e^{−x}`.
- `Pool.P0067.regret_Sub_le_fixed`. Let `A` be homogeneous, `0 < γ ≤ 1` and `ρ ≥ 0`. If
  `regret A ℓ' m ≤ ρ` for all `ℓ'` and all `m ≤ T` with `m ≤ H`, then
  `regret (Sub A γ) ℓ T ≤ (1/γ)·(ρ + T·(1+γ)^T / 2^(H+1))`.
- `Pool.P0067.exp3M_regret_prefix`: for P0018's `exp3M n T` and every `m ≤ T`,
  `regret (exp3M n T) ℓ m ≤ (1/η) log n + m·δc n T`. This is P0018's potential proof with the sum cut at `m`.
- `Pool.P0067.closed_form`: `(1/η) log n + T·δc n T ≤ (3/2)√((1+log n)(2n+1)(T+1)) + 1/2` (P0018's arithmetic,
  restated as a lemma).
- `Pool.P0067.δc_nonneg`.
- `Pool.P0067.exp3M_regret_prefix_sqrt`: the prefix bound in closed form.
- `Pool.P0067.regret_Sub_exp3M`: if `2(γT + x) ≤ H + 1` then
  `regret (Sub (exp3M n H) γ) ℓ T ≤ (1/γ)·((3/2)√((1+log n)(2n+1)(H+1)) + 1/2 + T e^{−x})`.
  With `H + 1 = ⌈2(γT + x)⌉` and `x = log(T/γ)`, this is `(3/2)√(2(1+log n)(2n+1)(T + x/γ + 1/γ)/γ) + 3/(2γ)` up to rounding, i.e.
  `O(√((1+log n) n T/γ))` when `γT ≥ log(T/γ)`. This rate is the arithmetic consequence and is not stated as a separate theorem.
  **Scope of the rate (revision after A1/C1):** the hypothesis `2(γT + x) ≤ H + 1` puts `x` inside the square root, so the bound contains a `√((1+log n)(2n+1)·2x)/γ` term. The form `O(√((1+log n) n T/γ))` therefore holds only for `x = O(γT)` and `H + 1 ≈ 2(γT + x)`; for larger `x` the `√(n·x)/γ` term dominates. When citing, quote the exact bound of `regret_Sub_exp3M`.
