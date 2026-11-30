type: definition
title: Model of memory-bounded adversarial bandits: fresh-coin state machines, expected regret, polylog-memory targets
tags: model, definitions, regret, memory

This PR fixes a concrete, fully finite model for the problem in BRIEF.md, so that upper and lower
bounds can be stated against one shared definition.

**Definitions (Pool/P0002/Model.lean).**
- `Pool.P0002.LossSeq n T := Fin T → Fin n → Bool`: an oblivious loss sequence (losses in {0,1}), fixed
  in advance. Nothing in the model lets it depend on the machine.
- `Pool.P0002.Machine n S R`: a randomized state machine with state set `S` and fresh coins in a finite `R`.
  It has an initial state `init`, a coin law `coin : R → ℝ` (nonnegative, summing to 1), `act : S → R → Fin n`
  and `next : S → R → Bool → S`. Every day a new coin is drawn independently, the arm `act s r` is pulled,
  only its loss `b` is observed, and the state becomes `next s r b`. A coin lives for one day; everything
  persistent is in `S`, so the memory is `log₂ |S|` bits on every execution path. Coin probabilities are
  arbitrary reals. Informal remark, not proved in Lean and with no constructor provided: for FINITE `S`, every
  finitely supported kernel `S → Dist(arm × (loss → S))` can be encoded by taking `R` to be a product of one
  coin space per state. Upper-bound authors whose probabilities depend on the state must build this encoding
  themselves. The machine is not given the day index: a clock must be stored in `S`. Informal remark, not
  proved here: this costs about log₂(T+1) bits.
- `Machine.stateAt`, `Machine.armAt`, `Machine.pathLoss` (loss along a coin sequence `ω : Fin T → R`),
  `Machine.coinProb ω = ∏ t, coin (ω t)`, and `Machine.expLoss ℓ = ∑ ω, coinProb ω * pathLoss ℓ ω` (exact
  expectation, a finite sum).
- `Pool.P0002.armLoss ℓ i`, `Machine.regretVs ℓ i = expLoss ℓ − armLoss ℓ i`, and
  `Machine.regret ℓ = ⨆ i, regretVs ℓ i`: expected regret against the best single arm in hindsight.
- `Pool.P0002.PolylogMem C k n T S`: `Real.logb 2 (card S) ≤ C * (Real.log (n*T))^k`.
- `Pool.P0002.AchievableWithPolylogMemory f`: there are `C > 0` and `k` such that for all `1 ≤ n ≤ T` some
  machine satisfies `PolylogMem C k n T S` and has `regret ≤ C (log nT)^k · f n T` on every loss sequence.
  The highest-priority upper-bound target is `f n T = √(nT)`.
- `Pool.P0002.AchievableOnFamily nOf f`: the regime version of the upper-bound target, only on the family
  `n = nOf T` (e.g. `nOf T = ⌊T^α⌋`), for all `T ≥ T₀` with `1 ≤ nOf T ≤ T`.
  `AchievableWithPolylogMemory.onFamily` (proved): the uniform target implies it for every family.
- `Pool.P0002.PolylogMemoryPenalty nOf g`: for EVERY `C` and `k` there is `T₀` such that for all `T ≥ T₀`,
  `1 ≤ nOf T ≤ T`, and every machine with `PolylogMem C k (nOf T) T S` has a loss sequence with
  `g T ≤ regret`. This is an "every fixed k" form as BRIEF.md requires for an impossibility result over the
  whole polylog class (e.g. `nOf T = ⌊T^α⌋`, `g T = T^((1+α)/2 + c)`). **Limitation:** `g` is chosen BEFORE
  `C` and `k`, so this predicate only expresses a gap that is the same for every memory exponent (the stronger
  form). The conjunct `1 ≤ nOf T` stops the target from holding vacuously (a machine with 0 arms does not
  exist).
- `Pool.P0002.PolylogMemoryPenaltyDep nOf g` with `g : ℝ → ℕ → ℕ → ℝ`: the same, but with bound `g C k T`,
  which may depend on `C` and `k`. This is the form BRIEF.md also allows ("the polynomial gap may … depend on
  k"), e.g. `g C k T = c(C,k)·T^((1+α)/2 + δ(C,k))` with `δ(C,k) > 0`. The positivity of the gap is part of the
  chosen `g`. `PolylogMemoryPenalty.dep` (proved): the uniform form implies this one.

**Basic API (proved).** `Machine.regretVs_le_regret`, `Machine.regret_le_iff` (for `n ≠ 0`:
`regret ≤ B ↔ ∀ i, regretVs ≤ B`), `Machine.sum_coinProb` (the coin-sequence probabilities sum to 1),
`Machine.coinProb_nonneg`, `Machine.pathLoss_nonneg`, `Machine.pathLoss_le` (≤ T),
`Machine.expLoss_nonneg`, `Machine.expLoss_le` (≤ T).

**Tests (Pool/P0002/Tests.lean), with positive and negative controls.**
- `expLoss_constMachine`: the always-arm-`a` machine has expected loss exactly `armLoss ℓ a`.
- `regret_const0` (regret 2 on a 2-day instance) and `regret_const1` (regret 0 when it pulls the best arm).
- `expLoss_switch` (= 2) versus `expLoss_const0_on_ℓsw` (= 1): a 2-state machine that switches arm after a
  loss behaves differently from the blind one, so the observed feedback drives the state.
- `expLoss_fairCoin`: a fair-coin machine has expected loss 1/2 on a 1-day instance.
- `regret_ge_half`: every machine (any memory, any coins) has regret ≥ 1/2 on one of two explicit 2-arm
  sequences. Hence `not_achievable_zero`: `AchievableWithPolylogMemory (fun _ _ => 0)` is false. And
  `achievable_linear`: rate `T` is achievable, so the upper-bound target is neither trivially true nor
  vacuous.
- `penalty_half_two` (the lower-bound target holds for the trivial bound 1/2 with n = 2),
  `not_penalty_zero_arms` (the degenerate family n = 0 is rejected), and `not_penalty_too_big` (a bound
  `T + 1` above any possible regret is refuted).
- `achievableOnFamily_linear` / `not_achievableOnFamily_zero`: the regime upper-bound target holds for rate `T`
  and fails for rate `0` on `n = 2`.
- `penaltyDep_half_two`, `penaltyDep_depends_on_k` (a bound `1/(k+2)` that really depends on `k` is expressible
  and holds), `not_penaltyDep_zero_arms`, `not_penaltyDep_too_big`: controls for the `k`-dependent target.
- `polylogMem_fin2` (1 bit fits `C = k = 1` at n = T = 2) and `not_polylogMem_fin4` (2 bits do not).

**Modelling choices, for reviewers.**
1. Expected regret (BRIEF.md: "in expectation (a high-probability bound is a stronger form)").
2. One shared coin law for all days. `R` is arbitrary, so we believe this loses no generality for finite `S` (an informal argument, not proved in Lean; see the `Machine` bullet).
3. `next` sees the same day's coin, as the arm choice does: the day's random bits stay in working memory
   during the day but do not persist.
4. The memory bound is on the state type, which is stricter than bounding reachable states.
5. The machine may depend on `(n, T)`: the targets quantify `∃ M` for each `(n, T)`.
6. Natural log in `PolylogMem`: the base is absorbed by `C`. At `n = T = 1` and `k ≥ 1` the budget is 1 state,
   which is enough since then any machine has regret 0. For `k = 0`, `(log 1)^0 = 1`, so the budget is `C` bits.
