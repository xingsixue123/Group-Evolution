type: definition
title: Model: memory-bounded single-query bandit machines, expected regret, memory in bits, target statements
tags: model, definitions, memory, regret

This PR fixes a common formal model for the problem of `/materials/BRIEF.md`, so that later upper
and lower bounds are stated against the same objects.

**Model (`Pool/P0001/Model.lean`).**
- `Pool.P0001.LossSeq n := ℕ → Fin n → Bool`: an oblivious loss sequence (`true` = loss 1); with
  horizon `T` only rounds `0, …, T-1` count.
- `Pool.P0001.Machine n`: a randomized state machine with a finite `State` type, an initial law
  `init : PMF State`, an arm law `act t s : PMF (Fin n)` and a transition law
  `next t s a b : PMF State` (round, state, pulled arm, observed loss bit). Every draw uses fresh
  coins (Mathlib `PMF.bind`), and only the state persists. Letting the next state depend on the
  pulled arm loses no generality: any extra coins shared between the arm choice and the transition
  can be resampled in `next` from their conditional law given the state and the arm.
- `Machine.stateDist`, `Machine.armDist`, `Machine.expLoss`: the law of the state at round `t`
  (forward recursion, exact because the adversary is oblivious), the law of the pulled arm, and the
  expected loss at round `t`.
- `Machine.memBits M = logb 2 (card State)`. This bounds the memory on every execution path,
  because the state set itself is finite.
- `cumLoss`, `bestLoss` (an `⨅` over the arms), `regret M ℓ T = Σ_{t<T} expLoss − bestLoss`
  (expected regret against the best fixed arm).
- Clock: the kernels may depend on `t`. `Machine.IsHomogeneous` says they do not.
  `Machine.withClock M T` stores the round number in the state, is homogeneous
  (`withClock_isHomogeneous`), has the same expected losses on rounds `t ≤ T` (`withClock_expLoss`)
  and the same regret (`regret_withClock`), and costs exactly `logb 2 (T+1)` extra bits
  (`memBits_withClock`). So the clocked and unclocked classes differ by `log₂(T+1)` bits.
- Basic facts: `expLoss_nonneg`, `expLoss_le_one`, `bestLoss_le_cumLoss`, `exists_bestLoss_eq`,
  `bestLoss_nonneg`, `regret_le` (regret ≤ T).

**Targets (`Pool/P0001/Targets.lean`).**
- `Family := (n T : ℕ) → 1 ≤ n → Machine n`. There is no machine on 0 arms (`PMF (Fin 0)` is empty),
  so an unrestricted family `(n T) → Machine n` cannot exist. The `1 ≤ n` argument avoids a
  vacuously false target.
- `MemoryBound F C k`: `memBits ≤ C (log (n T))^k` for all `1 ≤ n ≤ T`.
  `RegretBound F R`: regret `≤ R n T` for all `1 ≤ n ≤ T` and all loss sequences.
- `MinimaxPolylogAchievable` (positive resolution): a homogeneous family (no free clock) with
  polylog memory and regret `C' √(nT) (log nT)^k'`.
- `PolylogPenaltyAt α` (negative statement for `n = ⌊T^α⌋`): it states `0 < α ≤ 1` (for `α < 0`,
  `⌊T^α⌋ = 0` for `T ≥ 2` and the rest would be vacuous) and, for every `C` and every `k`, there is
  `δ > 0` such that, for all large `T`, every machine (clocked or not) on `⌊T^α⌋` arms with
  `memBits ≤ C (log (nT))^k` has regret `≥ T^δ √(nT)` on some loss sequence. This has the "for every
  fixed k" quantifier the brief requires, and `δ` may depend on `C, k`.
- `not_minimaxPolylogAchievable_of_polylogPenaltyAt`: `PolylogPenaltyAt α` implies
  `¬ MinimaxPolylogAchievable`. So the negative target really refutes the positive one.

**Tests (`Pool/P0001/Tests.lean`).**
- The one-state machine `constMachine 0` ignores feedback and has regret `T` on `ℓbad0` (arm 0 always
  loses). This is the negative control.
- `constMachine 1` has regret 0.
- `switchMachine` (2 states, switches arm after a loss) has regret exactly 1 (`switchMachine_expLoss`).
  This shows the feedback reaches the transition.
- `uniformMachine` has regret `T/2`. `lazySwitch` has a random transition and expected loss 1/2 at
  round 1.
- The memory of these machines is 0 or 1 bit, as expected (`constMachine_memBits`,
  `switchMachine_memBits`). The clock embedding adds `logb 2 (T+1)` bits.
- `not_polylogPenaltyAt_neg_one`: `PolylogPenaltyAt (-1)` is false (the range `0 < α ≤ 1` is part of
  the target, so it cannot hold vacuously for a negative exponent).
- `constFamily` satisfies `MemoryBound constFamily 0 0` and `RegretBound` with `R = T`, but not with
  `R = T/2`. This is the positive/negative control for the target predicates.

The `Fintype` instance on `Machine.State` is a scoped instance: other PRs use `open scoped Pool.P0001`.

Not modelled here: high-probability regret, randomized adversaries (a Yao-style lemma can be
added on top: a lower bound for a random `ℓ` gives one for some fixed `ℓ`), and re-readable shared
randomness.
