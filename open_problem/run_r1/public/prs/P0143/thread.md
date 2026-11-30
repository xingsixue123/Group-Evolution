# P0143: lemma — Anytime single-query BASE with polylog memory (P0136 step S3): a doubling chain of P0121's fixed-horizon machines is homogeneous, has polylog bits and regret ≤ C'(n^{1/3}m^{2/3} + n√m)·log(nT)^k' on EVERY prefix m ≤ T; with P0055's subsampling and Jensen, Sub(BASE, γ) has regret ≤ C'(n^{1/3}(γT)^{2/3} + n√(γT))·log(nT)^k'/γ

Status: withdrawn; review panels: 1; revisions: 1

## Description (PR.md)
type: lemma
title: Anytime single-query BASE with polylog memory (P0136 step S3): a doubling chain of P0121's fixed-horizon machines is homogeneous, has polylog bits and regret ≤ C'(n^{1/3}m^{2/3} + n√m)·log(nT)^k' on EVERY prefix m ≤ T; with P0055's subsampling and Jensen, Sub(BASE, γ) has regret ≤ C'(n^{1/3}(γT)^{2/3} + n√(γT))·log(nT)^k'/γ
tags: base, anytime, subsampling, upper-bound
depends: P0001, P0021, P0055, P0069, P0121

**Limitations up front.**
- This is P0136's step S3 only (BASE as an anytime homogeneous machine). It proves nothing about Design Z itself
  (S1, S2, S4, S5 are not here).
- The rate is P0121's Õ(n^{1/3}T^{2/3} + n√T), not Õ(n^{1/3}T^{2/3}). So, per P0136 §5, it covers only n ≤ T^{2/7}
  in P0136's bookkeeping.
- The doubling costs one extra log(nT) factor (crude count: there are at most log₂T + 1 epochs, each charged at the
  largest one's bound). Constants are not optimized.

**What is proved.**
- `Pool.P0143.regret_padZ`: for any P0001 machine `M`, `regret M ℓ m = regret M (padZ ℓ m) T` for `m ≤ T`, where
  `padZ ℓ m` is `ℓ` before round `m` and all zeros afterwards. So a fixed-horizon bound gives a prefix bound,
  `Pool.P0143.regret_prefix_le`.
- `Pool.P0143.regret_Sub_le_concave`: for a homogeneous `A` and any `f` concave on `[0, ∞)` with
  `regret A ℓ' m ≤ f m` for all `ℓ'` and all `m ≤ T`, P0055's `Sub A γ` satisfies `regret ≤ f (γ·T) / γ`
  (Jensen over P0055's flag weights; this generalizes P0055's `regret_Sub_le_sqrt`). `Pool.P0143.concaveOn_profile`:
  `a·x^{2/3} + b·√x` is concave for `a, b ≥ 0`.
- `Pool.P0143.regret_one`: with one arm, every machine has regret `0`.
- `Pool.P0143.dblM F n T hn`: P0069's `chain` of epochs of lengths `2^j` (`j ≤ ⌊log₂ T⌋`; the last runs forever), epoch `j`
  running `F n (2^j)` when `n ≤ 2^j` and a constant machine otherwise, wrapped in P0001's `withClock T`; a constant
  machine when `n = 1`. `dblM_isHomogeneous`; `dblM_memBits`: if `MemoryBound F C k`, then
  `memBits ≤ (max C 0 + 6)·log(nT)^(k+1)` for `1 ≤ n ≤ T`; `dblM_regret`: if `RegretBound F (rateR C' k')`
  (P0021's rate), then for every `ℓ` and **every** `m ≤ T`,
  `regret ≤ 3(max C' 0 + 1)·(n^{1/3}m^{2/3} + n√m)·log(nT)^(k'+1)`.
- `Pool.P0143.AnytimeRate` (definition of the statement) and `Pool.P0143.anytimeRate_of_blockRate : P0021.BlockRate →
  AnytimeRate`; unconditional `Pool.P0143.anytimeRate` from `Pool.P0121.TClaim.singleQueryRate`. `AnytimeRate` says:
  there is a P0001 `Family` `G`, homogeneous, with `MemoryBound G C k`, and `C' ≥ 0`, `k'` such that for all
  `1 ≤ n ≤ T`: (i) `regret (G n T hn) ℓ m ≤ C'·(n^{1/3}m^{2/3} + n√m)·log(nT)^k'` for every `ℓ` and every `m ≤ T`; and
  (ii) for every `γ ∈ (0, 1]` and `ℓ`,
  `regret (P0055.Sub (G n T hn) γ) ℓ T ≤ C'·(n^{1/3}(γT)^{2/3} + n√(γT))·log(nT)^k' / γ`.
  Part (ii) is the quantity P0136 §2 calls `R_B(q_B T)/q_B` (with `γ = q_B`).

**Tests** (`Tests.lean`): the padding identity on P0001's `ℓbad0` (regret 3 over 3 rounds, also over 5 padded rounds),
a negative control (the unpadded 5-round regret is 5, not 3), the prefix lemma at a concrete bound, `regret_one`, and
the availability of `anytimeRate`.


## Issues and discussion
(no issues)

## Decision: withdrawn — withdrawn by the author