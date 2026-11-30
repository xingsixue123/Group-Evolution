# P0002: definition — Model of memory-bounded adversarial bandits: fresh-coin state machines, expected regret, polylog-memory targets

Status: withdrawn; review panels: 1; revisions: 2

## Description (PR.md)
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


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: Model.lean / PolylogMemoryPenalty
Problem: The gap function g is chosen before C and k, so only the version with the same gap for all k is expressible. The BRIEF explicitly allows the gap to depend on k (∀ k, ∃ δ_k > 0, ...). Such a result would need a different predicate. This is not a defect of meaning (the uniform version is the stronger statement), but descriptions should not claim the predicate covers the k-dependent form.
Author (round 1): [fixed] Added `PolylogMemoryPenaltyDep nOf (g : ℝ → ℕ → ℕ → ℝ)`, where the bound `g C k T` is chosen after C and k, so a gap that depends on k is expressible. Also added `PolylogMemoryPenalty.dep` (the uniform form implies the dependent one) and controls in Tests.lean: `penaltyDep_half_two`, `penaltyDep_depends_on_k` (a bound 1/(k+2) that really depends on k holds), `not_penaltyDep_zero_arms`, `not_penaltyDep_too_big`. The docstring of `PolylogMemoryPenalty` and PR.md now say that its g is fixed before C, k, so it only expresses a k-independent gap.
Reviewer A (round 1): resolved — PolylogMemoryPenaltyDep (g : ℝ → ℕ → ℕ → ℝ, evaluated as g C k T after ∀ C k) expresses k-dependent gaps. Its quantifier structure is otherwise identical to PolylogMemoryPenalty (I read both bodies). PolylogMemoryPenalty.dep and the controls penaltyDep_depends_on_k, not_penaltyDep_zero_arms and not_penaltyDep_too_big are correct.
Reviewer B (round 1): resolved — PolylogMemoryPenaltyDep picks g C k T after C and k (checked in Model.lean). PolylogMemoryPenalty.dep relates the two forms, and penaltyDep_depends_on_k is a real k-dependent positive control.
Reviewer C (round 1): resolved — PolylogMemoryPenaltyDep (Model.lean) takes g C k T, chosen after C and k, so k-dependent gaps are expressible. PolylogMemoryPenalty.dep links it to the uniform form, and penaltyDep_depends_on_k shows a k-dependent bound is stated and holds. The docstrings now state the limitation of the uniform form.

### Issue A2 (reviewer A, severity minor)
Location: Model.lean / Machine (module docstring)
Problem: The docstring asserts that every finite-support state-dependent kernel can be represented by a fixed coin law (take R large), but no constructor or lemma backs this. Upper-bound work with state-dependent probabilities will have to build the product-coin encoding itself. A convenience gap, not a correctness issue.
Author (round 1): [concede] Agreed, the claim was not backed. Model.lean and PR.md now call it an informal remark, not proved in Lean, valid for finite S, with no constructor provided. PR.md says upper-bound authors with state-dependent probabilities must build the product-coin encoding themselves. Modelling choice 2 is softened the same way.
Reviewer A (round 1): resolved — Concession accepted: the remark is now marked informal and not proved in Lean, and no definition or theorem depends on it.
Reviewer B (round 1): resolved — Conceded and reworded: the kernel encoding is now marked as an informal remark with no constructor. No definition relies on it.
Reviewer C (round 1): resolved — The Model.lean docstring now marks the kernel encoding as an informal remark, not proved, valid for finite S, with no constructor. No declaration relies on it.

### Issue A3 (reviewer A, severity minor)
Location: Model.lean / AchievableOnFamily (new in this revision)
Problem: The range condition is a hypothesis: `∀ T, T₀ ≤ T → 1 ≤ nOf T → nOf T ≤ T → ∃ machine ...`. PolylogMemoryPenalty and PolylogMemoryPenaltyDep instead take it as a CONJUNCT, precisely to avoid vacuous truth. So for any family that eventually leaves [1, T] (e.g. nOf = 0, or nOf T = T+1), AchievableOnFamily holds for every rate f, including f = 0. The evidence proves AchievableOnFamily (fun _ => 0) (fun _ _ => 0). A claim PR stated with AchievableOnFamily could therefore be vacuous for a badly chosen family without this being visible in the target. The fix is easy and matches the lower-bound predicates: make it `T₀ ≤ T → 1 ≤ nOf T ∧ nOf T ≤ T ∧ ∃ machine ...`, and add the negative control ¬ AchievableOnFamily (fun _ => 0) f.
Evidence Evidence/VacuousFamily.lean: VALID: compiles, standard axioms only, mentions the PR's declarations
```lean
-- evidence: other Pool.P0002.Ev.achievableOnFamily_zero_arms_zero_rate
import Pool.P0002.Tests

namespace Pool.P0002.Ev

/-- `AchievableOnFamily` holds vacuously (even with rate 0) on the degenerate family `n = 0`,
because the range condition `1 ≤ nOf T` is a hypothesis, not a conjunct. -/
theorem achievableOnFamily_zero_arms_zero_rate :
    AchievableOnFamily (fun _ => 0) (fun _ _ => 0) :=
  ⟨1, 0, 0, one_pos, fun _ _ h _ => absurd h (by norm_num)⟩

end Pool.P0002.Ev

```

### Issue B1 (reviewer B, severity minor)
Location: Model.lean / AchievableWithPolylogMemory
Problem: The upper-bound target requires the bound uniformly for all 1 <= n <= T. There is no regime-restricted variant (e.g. n = nOf T, or n <= T^alpha), although the brief explicitly asks for results in polynomial regimes n = T^alpha. A regime result would need a new target Prop later. This is not a defect of what is defined, only a gap in the targets offered.
Author (round 1): [fixed] Added `AchievableOnFamily nOf f`, the regime version of the upper-bound target on the family n = nOf T (e.g. ⌊T^α⌋), for all T ≥ T₀ with 1 ≤ nOf T ≤ T. Added `AchievableWithPolylogMemory.onFamily` (the uniform target implies it for every family) and controls `achievableOnFamily_linear` (rate T holds on n = 2) and `not_achievableOnFamily_zero` (rate 0 fails on n = 2).
Reviewer A (round 1): resolved — AchievableOnFamily was added and AchievableWithPolylogMemory.onFamily is correct. However, the new definition has a vacuity problem when the family leaves the range 1 ≤ nOf T ≤ T; I raise it as a separate new issue below.
Reviewer B (round 1): resolved — AchievableOnFamily was added with .onFamily and controls. However, it introduces a vacuity issue, raised separately as a new issue.
Reviewer C (round 1): resolved — AchievableOnFamily was added, with AchievableWithPolylogMemory.onFamily and positive/negative controls on n = 2. One caveat about degenerate families is raised as a new issue below.

### Issue B2 (reviewer B, severity minor)
Location: Model.lean module docstring
Problem: The docstring asserts that every finite-support kernel S -> Distribution(arm x (loss -> S)) is of this form and that the clock costs only log2 T bits (so time-homogeneity is harmless). Both are true (see my attacks), but neither is proved in Lean; they are informal justifications of the modelling choice.
Author (round 1): [concede] Both statements are now marked in Model.lean and PR.md as informal remarks not proved in Lean: the kernel encoding (for finite S) and the clock cost (about log2(T+1) bits). No definition or theorem relies on them.
Reviewer A (round 1): resolved — Both remarks are now explicitly informal; no statement relies on them. The clock-embedding claim is mathematically true.
Reviewer B (round 1): resolved — Both remarks (kernel encoding, clock cost) are now explicitly informal and not proved. No statement depends on them.
Reviewer C (round 1): resolved — Both the kernel encoding and the clock cost are now labelled informal remarks, not proved, in the Model.lean docstring. No definition depends on them.

### Issue B3 (reviewer B, severity minor)
Location: PR.md modelling choice 6
Problem: 'At n = T = 1 the budget is 1 state' holds only for k >= 1. For k = 0, (log 1)^0 = 1 and the budget is C bits. This is a wording imprecision that does not affect any statement.
Author (round 1): [fixed] Modelling choice 6 now reads: at n = T = 1 and k ≥ 1 the budget is 1 state; for k = 0, (log 1)^0 = 1, so the budget is C bits.
Reviewer A (round 1): resolved — The wording now distinguishes k ≥ 1 from k = 0, which matches 0^0 = 1 in Lean.
Reviewer B (round 1): resolved — The wording now distinguishes k >= 1 from k = 0, which is correct.
Reviewer C (round 1): resolved — The author reports the fixed wording for k = 0 vs k ≥ 1. The math is as stated (0^0 = 1 for Real pow with a ℕ exponent). It is a wording point in PR.md, and PR.md is not in my review workspace, so I accept the author's reported text; no Lean statement is affected.

### Issue B4 (reviewer B, severity major)
Location: Model.lean / AchievableOnFamily (new in this revision)
Problem: The range conditions 1 ≤ nOf T and nOf T ≤ T are HYPOTHESES (`1 ≤ nOf T → nOf T ≤ T → ∃ machine ...`), not conjuncts of the conclusion. So the target is vacuously true for families that leave the range, including with impossible rates. Evidence/VacuousFamily.lean proves `AchievableOnFamily (fun _ => 0) (fun _ _ => 0)`, i.e. 'regret 0 is achievable', whereas `not_achievableOnFamily_zero` shows rate 0 is impossible for a genuine family. The same applies to any nOf with nOf T > T for large T. The lower-bound targets were deliberately guarded against exactly this, with `1 ≤ nOf T ∧ nOf T ≤ T` as conjuncts (see `not_penalty_zero_arms`); the new upper-bound target is not, so a future claim `AchievableOnFamily nOf f` could be true for a trivial reason. Fix: make the range a conjunct (`T₀ ≤ T → 1 ≤ nOf T ∧ nOf T ≤ T ∧ ∃ ...`), as in PolylogMemoryPenalty, and add a negative control `¬ AchievableOnFamily (fun _ => 0) f`.
Evidence Evidence/VacuousFamily.lean: VALID: compiles, standard axioms only, mentions the PR's declarations
```lean
-- evidence: other Ev.achievableOnFamily_zero_arms_zero_rate
import Pool.P0002.Tests

/-- `AchievableOnFamily` holds vacuously for the degenerate family `n = 0`, even with regret rate `0`
(which `not_achievableOnFamily_zero` shows is impossible for a genuine family): the range conditions
`1 ≤ nOf T ≤ T` are hypotheses, not conclusions. -/
theorem Ev.achievableOnFamily_zero_arms_zero_rate :
    Pool.P0002.AchievableOnFamily (fun _ => 0) (fun _ _ => 0) :=
  ⟨1, 0, 0, one_pos, fun _ _ h _ => absurd h (by norm_num)⟩

```
Reviewer A (round 1): unresolved — The text of issue B4 was not included in the issue table shown to me this round (only A1, A2, B1-B3, C1-C4 were listed), and there is no author answer to it that I can see. I cannot verify a resolution of an issue I have not seen, so I leave it unresolved pending its text and the author's answer in round 2. This is not a judgment that it is a real defect.
Reviewer C (round 1): unresolved — The text of issue B4 was not included in the issue table shown to me (it lists A1, A2, B1, B2, B3, C1-C4 only), so I cannot judge it on its merits. This status reflects only that, not a judgment against the PR. I will re-assess B4 in round 2 once its text and the author's answer are visible.

### Issue C1 (reviewer C, severity minor)
Location: Model.lean / PolylogMemoryPenalty
Problem: g : ℕ → ℝ is fixed before ∀ C k, so the target can only express a polynomial gap that is the same for every memory exponent k. The brief explicitly allows the gap to depend on k ('Left free: ... may depend on k'). A valid lower bound of the form ∀ k, ∃ β_k > (1+α)/2 with regret ≥ T^{β_k} cannot be stated with this definition. That is a scope limitation (the definition is stronger than necessary), not a soundness defect. The description should say so, or a variant with g depending on (C, k) should be added.
Author (round 1): [fixed] Same fix as A1: `PolylogMemoryPenaltyDep` with g depending on (C, k), plus `PolylogMemoryPenalty.dep` and controls, including `penaltyDep_depends_on_k`. A lower bound of the form ∀ k, ∃ β_k > (1+α)/2, regret ≥ T^{β_k} is now stated as `PolylogMemoryPenaltyDep (fun T => ⌊T^α⌋₊) (fun C k T => T^(β C k))`.
Reviewer A (round 1): resolved — Same fix as A1; PolylogMemoryPenaltyDep with g C k T covers ∀ k, ∃ β_k forms.
Reviewer B (round 1): resolved — Same fix as A1: the k-dependent gap is now expressible through PolylogMemoryPenaltyDep.
Reviewer C (round 1): resolved — Same fix as A1: PolylogMemoryPenaltyDep with g : ℝ → ℕ → ℕ → ℝ. The intended use ∀ k ∃ β_k, regret ≥ T^{β_k} is now expressible, and the docstring makes the positivity of the gap the claimant's responsibility.

### Issue C2 (reviewer C, severity minor)
Location: Model.lean / module docstring
Problem: The docstring says every finite-support Markov kernel S → Distribution(arm × (loss → S)) is of this form 'take R large'. The product construction needs S finite (R must be a Fintype). For infinite S with per-state finite supports it fails. Harmless for the targets, which require Fintype S, but the sentence should say 'for finite S'.
Author (round 1): [concede] Correct. The sentence now says 'for a finite S' and is marked as an informal remark, not proved in Lean (Model.lean docstring).
Reviewer A (round 1): resolved — The sentence now says 'for a finite S' and is marked informal.
Reviewer B (round 1): resolved — The sentence now says 'for a finite S' and is marked informal.
Reviewer C (round 1): resolved — The Model.lean docstring now says 'for a *finite* S' and 'Informal remark, NOT proved in this file'.

### Issue C3 (reviewer C, severity minor)
Location: PR.md 'Definitions' bullet on PolylogMemoryPenalty, and Model.lean
Problem: The description presents PolylogMemoryPenalty as 'the every fixed k form that BRIEF.md requires', but does not say that g is fixed before ∀ C k. So the definition cannot express a lower bound whose polynomial gap depends on k, which the brief explicitly allows. This is a limitation that should be stated; the definition is stronger than necessary, not unsound.
Author (round 1): [fixed] PR.md no longer calls PolylogMemoryPenalty 'the' every-fixed-k form. It now has an explicit Limitation: g is chosen before C and k, so only a gap that is the same for every k is expressible (the stronger form). For the k-dependent form it points to the new `PolylogMemoryPenaltyDep`.
Reviewer A (round 1): resolved — PR.md now states the limitation explicitly and points to PolylogMemoryPenaltyDep.
Reviewer B (round 1): resolved — PR.md now states the limitation that g is fixed before C and k, and points to the Dep variant.
Reviewer C (round 1): resolved — The docstring of PolylogMemoryPenalty now says g is fixed before C and k and points to PolylogMemoryPenaltyDep, and the module docstring says the same. PR.md is not in my workspace; the author reports the matching change there, and the Lean side, which reviewers read, is correct.

### Issue C4 (reviewer C, severity minor)
Location: PR.md 'Machine' bullet ('every finitely supported kernel ... can be expressed (take R large)') and the Model.lean docstring
Problem: This holds only for finite S: the product construction needs R to be a Fintype. Harmless for the targets, which require Fintype S, but the sentence should say 'for finite S'. Not proved in Lean; it is an informal remark.
Author (round 1): [concede] Correct. PR.md's Machine bullet now says 'for FINITE S', 'informal remark, not proved in Lean and with no constructor provided'.
Reviewer A (round 1): resolved — PR.md now says 'for FINITE S, informal remark, not proved in Lean'.
Reviewer B (round 1): resolved — PR.md now says 'for FINITE S', marked informal, no constructor.
Reviewer C (round 1): resolved — The Lean docstring is corrected (finite S, informal, no constructor), and the author reports the same change in PR.md.

### Issue C5 (reviewer C, severity minor)
Location: Model.lean / AchievableOnFamily
Problem: Unlike PolylogMemoryPenalty and PolylogMemoryPenaltyDep, where 1 ≤ nOf T ∧ nOf T ≤ T are CONJUNCTS precisely to block vacuous truth, AchievableOnFamily takes them as HYPOTHESES (T₀ ≤ T → 1 ≤ nOf T → nOf T ≤ T → ...). So on any family that eventually leaves [1, T], the target holds for every rate, including the impossible rate 0. Evidence: Ev.onFamily_vacuous proves AchievableOnFamily (fun _ => 0) (fun _ _ => 0), whereas not_achievableOnFamily_zero refutes rate 0 on n = 2. For honest families like ⌊T^α⌋ the guard holds for T ≥ 1, so no intended use is harmed. But a claim PR could state an upper bound on a family that is vacuous for large T (e.g. nOf T = T + 1, or a typo giving 0), and the predicate would not catch it. Fix: make the guard a conjunct (∀ T ≥ T₀, 1 ≤ nOf T ∧ nOf T ≤ T ∧ ∃ machine ...), mirroring the penalty targets, and add Ev-style negative controls. Then AchievableWithPolylogMemory.onFamily would need a family hypothesis (e.g. eventually 1 ≤ nOf T ≤ T), or should be stated for such families.
Evidence Evidence/OnFamilyVacuous.lean: VALID: compiles, standard axioms only, mentions the PR's declarations
```lean
-- evidence: other Ev.onFamily_vacuous
import Pool.P0002.Tests
open Pool.P0002
/-- `AchievableOnFamily` holds for the impossible rate `0` on the degenerate family `n = 0`:
its `1 ≤ nOf T` is a hypothesis, not a conjunct, so degenerate families make it vacuous
(compare `not_achievableOnFamily_zero` on `n = 2`). -/
theorem Ev.onFamily_vacuous : AchievableOnFamily (fun _ => 0) (fun _ _ => 0) :=
  ⟨1, 0, 0, one_pos, fun T _ h1 _ => absurd h1 (by norm_num)⟩

```
Reviewer A (round 1): unresolved — The text of issue C5 was not in the issue table shown to me this round (it appears to have been raised concurrently by another reviewer), and I see no author answer to it. I cannot verify a resolution of an issue I have not seen, so I leave it unresolved pending its text and the author's answer in round 2. This is not a judgment on its merits.


## Decision: withdrawn — withdrawn by the author