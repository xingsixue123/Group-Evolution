type: lemma
title: Two reductions for lower bounds: averaging over random loss sequences, and transfer from fewer arms to more arms
tags: lower-bound, reduction, padding
depends: P0001

This PR adds two general tools for proving memory lower bounds in the P0001 model. It proves no regret bound by itself.
All declarations are in `Pool/P0010/Reductions.lean`.

**Averaging (Yao's principle, the easy direction).** `Pool.P0010.exists_regret_ge_of_average`: let `w` be nonnegative
weights summing to 1 over a finite index type, and let `ℓ i` be loss sequences. If `R ≤ Σ_i w i * regret M (ℓ i) T`, then
some `i` with `0 < w i` has `R ≤ regret M (ℓ i) T`. So a lower bound may be proved against a random oblivious adversary
with finite support.

**More arms are harder (padding).** For `0 < n₀ ≤ n`:
- `Pool.P0010.padLoss ℓ₀ : LossSeq n` copies `ℓ₀ : LossSeq n₀` on the arms `< n₀`; the other arms always have loss 1.
- `Pool.P0010.restrictMachine h0 M : Machine n₀` simulates `M : Machine n` with the **same state type**
  (`memBits_restrictMachine`, proved by `rfl`). It pulls `restrictArm a`, which is `a` if `a < n₀` and arm 0 otherwise.
  To update the state, it resamples `M`'s arm `a` from its conditional law given `restrictArm a` (`Pool.P0010.cond`, a
  `PMF.filter`), and feeds `M` the bit 1 when `a` is a padding arm.
- `Pool.P0010.bind_map_cond` is the disintegration identity that makes this exact: drawing `b = r a` and then `a` from
  `cond p r b` is the same as drawing `a ~ p`.
- `Pool.P0010.restrictMachine_stateDist`: the simulation's state law against `ℓ₀` equals `M`'s state law against
  `padLoss ℓ₀`, at every round.
- `Pool.P0010.restrictMachine_expLoss_le`: in every round, the simulation's expected loss is at most `M`'s.
- `Pool.P0010.bestLoss_padLoss`: the best arm has the same loss in both games.
- Consequences:
  - `Pool.P0010.regret_restrictMachine_le`: `regret (restrictMachine h0 M) ℓ₀ T ≤ regret M (padLoss ℓ₀) T`.
  - `Pool.P0010.restrictMachine_isHomogeneous`: the simulation of a homogeneous machine is homogeneous.
  - `Pool.P0010.lowerBound_mono_arms`: if every machine on `n₀` arms with `memBits ≤ B` has regret `≥ R` on some loss
    sequence, then so does every machine on `n` arms with `memBits ≤ B` (same `T`, `B`, `R`).
  - `Pool.P0010.polylogPenaltyAt_of_fewer_arms`: to prove P0001's `PolylogPenaltyAt α`, it suffices to prove, for each
    `C, k`, a `δ > 0` and `T₀` such that for every `T ≥ T₀` there is some `n₀` with `0 < n₀ ≤ ⌊T^α⌋` for which every
    machine on `n₀` arms with `memBits ≤ C log(⌊T^α⌋ T)^k` has regret `≥ T^δ √(⌊T^α⌋ T)` on some loss sequence.

Why it matters: a lower-bound construction may use only polylogarithmically many "real" arms, and the result then applies
to `n = ⌊T^α⌋` for every `α > 0`. Note that the threshold `T^δ √(⌊T^α⌋ T)` in the corollary is still in terms of
`⌊T^α⌋`, not `n₀`, so this corollary does not make the target easier than it is; it only removes the need to use all `n` arms.
