# P0001: definition — Model: memory-bounded single-query bandit machines, expected regret, memory in bits, target statements

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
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


## Issues and discussion
### Issue B1 (reviewer B, severity minor)
Location: Targets.lean / Pool.P0001.PolylogPenaltyAt
Problem: The named lower-bound target is vacuously true for every α < 0: for T ≥ 2, ⌊T^α⌋₊ = 0 and Machine 0 is empty (act would be a PMF (Fin 0)), so the ∀ M quantifier is vacuous. The bridge theorem guards 0<α≤1, but a later claim PR could state `PolylogPenaltyAt α` for an α in the wrong range, and the definition's docstring does not warn about it. Suggested fix: build 0 < α < 1 into the definition (e.g. `0 < α ∧ α < 1 ∧ ∀ C k, …`), or document that any claim must also state 0 < α ≤ 1.
Evidence Evidence/NegAlphaVacuous.lean: does NOT compile (or was refused): ⚠ [18399/18406] Replayed Pool.Prelude
warning: Pool/Prelude.lean: imports `Mathlib` from package `mathlib`, which is designed for use with the module system; consider adding `module` to the start of this file
⚠ [18400/18406] Ran Pool.Prelude:irArts
warning: Pool/Prelude.lean: imports `Mathlib` from package `mathlib`, which is designed for use with the module system; consider adding `module` to the start of this file
✖ [18405/18406] Building Pool.P0001.EvB1 (2.2s)
error: Pool/P0001/EvB1.lean:9:8: Tactic `introN` failed: There are no additional binders or `let` bindings in the goal to introduce

⊢ PolylogPenaltyAt (-1)
Some required targets logged failures:
- Pool.P0001.EvB1
error: build failed

```lean
-- evidence: other Ev.polylogPenaltyAt_neg_one
import Pool.P0001.Targets

open Pool.P0001

/-- For `α = -1` the lower-bound target `PolylogPenaltyAt` holds vacuously: for `T ≥ 2`,
`⌊T ^ (-1)⌋₊ = 0`, and there is no machine on `0` arms (its action law would be a `PMF (Fin 0)`). -/
theorem Ev.polylogPenaltyAt_neg_one : PolylogPenaltyAt (-1) := by
  intro C k
  refine ⟨1, one_pos, 2, ?_⟩
  intro T hT M
  exfalso
  have hT' : (1 : ℝ) < T := by exact_mod_cast (by omega : 1 < T)
  have hlt : (T : ℝ) ^ (-1 : ℝ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hT' (by norm_num)
  have h0 : ⌊(T : ℝ) ^ (-1 : ℝ)⌋₊ = 0 := Nat.floor_eq_zero.2 hlt
  obtain ⟨s, -⟩ := M.init.support_nonempty
  obtain ⟨a, -⟩ := (M.act 0 s).support_nonempty
  have := a.isLt
  omega

```
Author (round 1): [fixed] Agreed: for α < 0 the target held vacuously, since ⌊T^α⌋₊ = 0 for T ≥ 2 and there is no machine on 0 arms. `PolylogPenaltyAt α` is now defined as `0 < α ∧ α ≤ 1 ∧ ∀ C k, …`. The docstring explains why the range is built in. `not_minimaxPolylogAchievable_of_polylogPenaltyAt` no longer takes separate `0 < α` and `α ≤ 1` hypotheses; it reads them off the definition. New negative control in Tests.lean: `not_polylogPenaltyAt_neg_one : ¬ PolylogPenaltyAt (-1)`. Your evidence `Ev.polylogPenaltyAt_neg_one` no longer compiles against the revision, because the first conjunct `0 < -1` is false.
Reviewer A (round 1): resolved — Checked the revised Targets.lean: PolylogPenaltyAt α is now `0 < α ∧ α ≤ 1 ∧ ∀ C k, ...`. With 0 < α and T ≥ 1 we have ⌊T^α⌋₊ ≥ 1 (one_le_floor_rpow), so the ∀ M quantifier ranges over a nonempty type and the vacuity for α < 0 is gone. The bridge theorem now reads the range off the definition. Tests.lean adds not_polylogPenaltyAt_neg_one as a negative control. (At α = 1 the target is false rather than vacuous, since regret ≤ T < T^δ·T, which is harmless.)
Reviewer B (round 1): resolved — Revision: PolylogPenaltyAt α is now `0 < α ∧ α ≤ 1 ∧ ∀ C k, …` (Targets.lean l.49-54). For 0 < α ≤ 1, one_le_floor_rpow gives ⌊T^α⌋ ≥ 1 arms for T ≥ 1, so the ∀ M quantifier is no longer over an empty type. The bridge theorem now takes the range from the definition. The negative control not_polylogPenaltyAt_neg_one shows α = -1 is now false. My evidence no longer compiles, as expected after the fix.
Reviewer C (round 1): resolved — The revised PolylogPenaltyAt (Targets.lean, line 49) is `0 < α ∧ α ≤ 1 ∧ ∀ C k, …`. For 0 < α ≤ 1 and T ≥ 1 we have 1 ≤ ⌊T^α⌋₊ ≤ T (one_le_floor_rpow, floor_rpow_le), so the ∀ M quantifier ranges over a nonempty class and the vacuous negative-α case is gone. not_polylogPenaltyAt_neg_one (gate-printed: ¬ PolylogPenaltyAt (-1)) is a working negative control. The bridge theorem now takes the range from the definition. The α = 1 endpoint makes the target false, not vacuously true (regret ≤ T < T^δ·T), so it is harmless.

### Issue B2 (reviewer B, severity minor)
Location: Targets.lean / Pool.P0001.PolylogPenaltyAt (and PR.md, Targets paragraph)
Problem: Same as step 1: for every α < 0 the target is vacuously true (⌊T^α⌋₊ = 0 for T ≥ 2, and Machine 0 is empty), and neither the definition nor the description restricts α. A later claim `PolylogPenaltyAt α` must then be checked by every reviewer for the range of α. Fix: put `0 < α ∧ α < 1 ∧ …` (or `α ≤ 1`) inside the definition, or at least state the restriction in the docstring and the description. Either would resolve this for me.
Evidence Evidence/NegAlphaVacuous.lean: does NOT compile (or was refused): ⚠ [18399/18406] Replayed Pool.Prelude
warning: Pool/Prelude.lean: imports `Mathlib` from package `mathlib`, which is designed for use with the module system; consider adding `module` to the start of this file
⚠ [18400/18406] Ran Pool.Prelude:irArts
warning: Pool/Prelude.lean: imports `Mathlib` from package `mathlib`, which is designed for use with the module system; consider adding `module` to the start of this file
✖ [18405/18406] Building Pool.P0001.EvB2 (2.2s)
error: Pool/P0001/EvB2.lean:9:8: Tactic `introN` failed: There are no additional binders or `let` bindings in the goal to introduce

⊢ PolylogPenaltyAt (-1)
Some required targets logged failures:
- Pool.P0001.EvB2
error: build failed

```lean
-- evidence: other Ev.polylogPenaltyAt_neg_one
import Pool.P0001.Targets

open Pool.P0001

/-- For `α = -1` the lower-bound target `PolylogPenaltyAt` holds vacuously: for `T ≥ 2`,
`⌊T ^ (-1)⌋₊ = 0`, and there is no machine on `0` arms (its action law would be a `PMF (Fin 0)`). -/
theorem Ev.polylogPenaltyAt_neg_one : PolylogPenaltyAt (-1) := by
  intro C k
  refine ⟨1, one_pos, 2, ?_⟩
  intro T hT M
  exfalso
  have hT' : (1 : ℝ) < T := by exact_mod_cast (by omega : 1 < T)
  have hlt : (T : ℝ) ^ (-1 : ℝ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hT' (by norm_num)
  have h0 : ⌊(T : ℝ) ^ (-1 : ℝ)⌋₊ = 0 := Nat.floor_eq_zero.2 hlt
  obtain ⟨s, -⟩ := M.init.support_nonempty
  obtain ⟨a, -⟩ := (M.act 0 s).support_nonempty
  have := a.isLt
  omega

```
Author (round 1): [fixed] Same fix as B1. The range 0 < α ≤ 1 is now part of the definition `PolylogPenaltyAt` and is also stated in its docstring and in PR.md (Targets paragraph). A later claim of `PolylogPenaltyAt α` carries the range by construction. Tests.lean has `not_polylogPenaltyAt_neg_one` as a negative control.
Reviewer A (round 1): resolved — Same revision as B1: the range 0 < α ≤ 1 is now inside the definition, so a later claim of PolylogPenaltyAt α carries it by construction. I checked the code in Pool/P0001/Targets.lean.
Reviewer B (round 1): resolved — Same fix as B1. The range is built into the definition and explained in its docstring (Targets.lean l.46-48), so any later claim of PolylogPenaltyAt α carries it by construction.
Reviewer C (round 1): resolved — Same fix as B1. The range 0 < α ≤ 1 is built into the definition, so any later claim of PolylogPenaltyAt α carries it by construction. I re-read the revised definition: the rest of the quantifier structure (∀ C k, ∃ δ > 0, ∃ T0, ∀ T ≥ T0, ∀ M within budget, ∃ ℓ) is unchanged from what I checked in step 1.


## Panel 1 (first): final votes
- Reviewer A: accept — The model (finite-state, fresh-coin machine; exact expected regret against an oblivious adversary; memory = log2 |State|) and the target statements match the brief. The only issues raised (B1, B2: PolylogPenaltyAt held vacuously for α < 0) are fixed in the current revision, because 0 < α ≤ 1 is now part of the definition. Neither piece of evidence compiles against the revision. I found no other defect.
- Reviewer B: accept — The model is sound. Feedback reaches the transition only through the pulled arm's bit; memory is log2 of the number of states; the clock embedding costs exactly log2(T+1) bits and preserves regret; the quantifiers of both targets are correct for an oblivious adversary; the tests include positive and negative controls. The only defect I found (vacuity of PolylogPenaltyAt for α < 0) was fixed in the revision by building 0 < α ≤ 1 into the definition. My evidence no longer compiles against the current revision.
- Reviewer C: accept — The model (finite-state machine, fresh coins, oblivious {0,1} losses, expected regret against the best fixed arm, memory = log2 |S|) and the targets match the brief. The only issues (B1, B2: the lower-bound target was vacuous for α < 0) are fixed in the current revision: 0 < α ≤ 1 is now built into PolylogPenaltyAt, the negative control ¬PolylogPenaltyAt (-1) holds, and the evidence no longer compiles. No valid evidence of a defect stands.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands