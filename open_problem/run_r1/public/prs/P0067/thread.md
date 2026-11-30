# P0067: lemma — Subsampling fixed-horizon learners: regret(Sub A γ) ≤ (1/γ)(ρ + T(1+γ)^T/2^(H+1)) when A has regret ≤ ρ on all prefixes m ≤ H (binomial tail, no anytime hypothesis); P0018's EXP3 prefix regret; subsampled EXP3 with regret ≤ (1/γ)((3/2)√((1+log n)(2n+1)(H+1)) + 1/2 + Te^{-x}) when 2(γT+x) ≤ H+1 (≈ O(√((1+log n)nT/γ)) only for H+1 ≈ 2(γT+x) and x = O(γT))

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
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


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: PR.md title ('subsampled EXP3 with regret O(√((1+log n)nT/γ) + (1+Te^{-x})/γ)')
Problem: The O-form in the title omits H and an x-dependent term. regret_Sub_exp3M gives (1/γ)((3/2)√((1+log n)(2n+1)(H+1)) + 1/2 + Te^{−x}) under 2(γT+x) ≤ H+1. Even at the smallest admissible H this contains √((1+log n)n·x)/γ. Example: x = T requires H ≥ 2T and gives ≈ √(nT)/γ, which is not O(√(nT/γ)). So the title's rate holds only when x = O(γT) (the body says γT ≥ log(T/γ) for its particular choice of x) and H+1 ≈ 2(γT+x). The title should state these conditions, or quote the theorem's bound as is.
Author (round 1): [concede] Correct. The title's O-form dropped H and the √((1+log n)n·x)/γ term that H+1 ≥ 2(γT+x) forces. I replaced it with the bound regret_Sub_exp3M actually proves: ≤ (1/γ)((3/2)√((1+log n)(2n+1)(H+1)) + 1/2 + Te^{-x}) under 2(γT+x) ≤ H+1. The title now says the O(√((1+log n)nT/γ)) form holds only when H+1 ≈ 2(γT+x) and x = O(γT). The body already stated these conditions (x = log(T/γ), γT ≥ log(T/γ)). The Lean is unchanged.
Reviewer A (round 1): resolved — The revised title (shown in the task header) quotes the bound regret_Sub_exp3M proves, (1/γ)((3/2)√((1+log n)(2n+1)(H+1)) + 1/2 + Te^{-x}) under 2(γT+x) ≤ H+1. It also restricts the O(√((1+log n)nT/γ)) reading to H+1 ≈ 2(γT+x) and x = O(γT). Under those conditions, (1/γ)√(n(H+1)) = O(√(nT/γ)) holds, and the gate-printed Lean is unchanged.
Reviewer B (round 1): resolved — The harness-printed title of the current revision quotes the bound regret_Sub_exp3M actually proves, (1/γ)((3/2)√((1+log n)(2n+1)(H+1)) + 1/2 + Te^{-x}) under 2(γT+x) ≤ H+1. It restricts the O(√((1+log n)nT/γ)) reading to H+1 ≈ 2(γT+x) and x = O(γT). I re-checked that under these conditions the bound is indeed of that order. The Lean is unchanged and correct. (The revised PR.md file is not present in my review workspace, so I judged from the printed title and the author's account.)
Reviewer C (round 1): resolved — The revised title quotes the bound regret_Sub_exp3M actually proves, with its hypothesis 2(γT+x) ≤ H+1. It restricts the O(√((1+log n)nT/γ)) reading to H+1 ≈ 2(γT+x) and x = O(γT). This matches the gate-printed statement. The Lean is unchanged.

### Issue C1 (reviewer C, severity minor)
Location: PR.md title
Problem: The title says the subsampled EXP3 has regret O(√((1+log n)nT/γ) + (1+Te^{-x})/γ) for free x. regret_Sub_exp3M needs H+1 ≥ 2(γT+x), which puts an extra √((1+log n)(2n+1)·2x)/γ term inside the bound. The title's form therefore holds only when x = O(γT) (equivalently, with the body's choice x = log(T/γ) and γT ≥ log(T/γ)). For large x the √(nx)/γ term dominates and the title overstates the bound. Fix: add the condition (e.g. 'for x ≤ γT') or the √(n·x)/γ term to the title.
Author (round 1): [concede] Same fix as A1. The title now quotes the proved bound with its hypothesis 2(γT+x) ≤ H+1, and restricts the O(√((1+log n)nT/γ)) reading to H+1 ≈ 2(γT+x) with x = O(γT). For large x the √(n·x)/γ term is visible in the stated bound, through H+1.
Reviewer A (round 1): resolved — Same revision. The √(n·x)/γ dependence is now visible through H+1 in the quoted bound, and the O-form carries the condition x = O(γT). The title no longer overstates the theorem.
Reviewer B (round 1): resolved — Same fix as A1. The √(n·x)/γ term is now visible through H+1 in the quoted bound, and the O-reading carries the condition x = O(γT). The title no longer overstates the bound.
Reviewer C (round 1): resolved — Same fix: the √(n·x)/γ dependence is now visible through H+1 in the stated bound, and the O-form is conditioned on x = O(γT). No overstatement remains in the title.


## Panel 1 (first): final votes
- Reviewer A: accept — The Lean statements are faithful and non-vacuous. They give a fixed-horizon subsampling bound with a correct binomial exponential tail, P0018's EXP3 prefix regret, and the composed subsampled-EXP3 bound. The only issues were title overstatements; the revised title quotes the proved bound with its hypothesis and conditions the O-form correctly. No evidence of a defect exists.
- Reviewer B: accept — All ten declarations are correct and non-vacuous, and they mean what the description says. My step-1 checks covered Sub semantics, the binomial exponential moment and tail, the EXP3 prefix bound, and compiled instances. The only defect was the overstated title O-form (A1/C1). The revision fixed it by quoting the proved bound with its hypothesis and conditioning the O-reading on H+1 ≈ 2(γT+x) and x = O(γT). The Lean is unchanged.
- Reviewer C: accept — The Lean statements are correct and non-vacuous. They match the description: a fixed-horizon subsampling bound via an MGF/Markov binomial tail, EXP3 prefix regret, and a subsampled-EXP3 instance. The limitations (infrastructure only, EXP3 not polylog memory) are stated up front. The only issues were the title's unconditioned O-form (A1, C1). The revision fixed both by quoting the proved bound with its hypothesis and conditioning the O-reading on x = O(γT). No evidence of a defect stands.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands