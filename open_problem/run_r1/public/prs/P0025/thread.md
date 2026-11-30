# P0025: lemma — Fixed-share Hedge: pathwise local-norm regret against every arm on every interval [u, u+d)

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: Fixed-share Hedge: pathwise local-norm regret against every arm on every interval [u, u+d)
tags: hedge, interval-regret, fixed-share, infrastructure
depends: P0009

Deterministic (pathwise) statements, no probability. They are the standard fixed-share companion of P0009 (Hedge) and
P0019 (sleeping experts). Limitation: this is a full-information inequality for arbitrary nonnegative losses. It is not
yet wrapped as a P0001 machine (EXP3 with fixed share). To use it for bandits, feed importance-weighted estimates as `c`,
as in P0009.

**Setting.** Finite nonempty arm set `ι` (K = |ι|), learning rate η > 0, share rate β ∈ (0,1), nonnegative losses
`c t i` (unbounded and arbitrary, so they may be adaptive). Weights `Pool.P0025.fsw`:
- `w 0 i = 1`;
- `w (t+1) i = (1-β)·w t i·e^{-η c t i} + (β/K)·Σ_j w t j·e^{-η c t j}`.

The distribution `Pool.P0025.prob` is `w t i / Σ_j w t j`. Sharing conserves the total weight (`Pool.P0025.W_succ`).
Every arm keeps at least the fraction β/K of the total weight (`Pool.P0025.share_le_fsw`,
`Pool.P0025.log_W_div_fsw_le`).

**Main results.**
- `Pool.P0025.fixedShare_interval_regret`: for 0 < β < 1, η > 0, every start `u`, length `d` and arm `f`,

    Σ_{t∈[u,u+d)} (⟨p t, c t⟩ − c t f) ≤ (log(K/β) + d·log(1/(1−β)))/η + (η/2)·Σ_{t∈[u,u+d)} ⟨p t, (c t)²⟩.

- `Pool.P0025.fixedShare_interval_regret'`: the same with `d·log(1/(1−β))` replaced by `2βd`, for 0 < β ≤ 1/2
  (via `Pool.P0025.log_one_div_one_sub_le`).

- `Pool.P0025.fixedShare_interval_regret_bounded`: for losses in [0,1] (pathwise), the local-norm term is at most d,
  giving `Σ_{t∈[u,u+d)} (⟨p t, c t⟩ − c t f) ≤ (log(K/β) + 2βd)/η + ηd/2`.

**Why it matters.** For losses in [0,1], with β = 1/(2T), d ≤ B ≤ T and η = √(log(2KT)/B),
`fixedShare_interval_regret_bounded` gives regret O(√(B log(KT))) against every arm on every interval of length ≤ B,
pathwise. For importance-weighted bandit estimates `c`, the local-norm term Σ_t ⟨p_t, c_t²⟩ is bounded only in
expectation (by K·d), so the bandit rate Õ(√(KB)) needs a separate expectation argument. **That argument is not
proved in this PR.** This is interval regret at one fixed scale B, not strongly adaptive regret. Pool-based designs need
it when certificate intervals start mid-epoch (P0014 §2, P0020 §3). P0019 covers an arm's whole awake period. This
lemma covers arbitrary sub-intervals.

**Tests** (`Pool/P0025/Tests.lean`):
- `Pool.P0025.fsw_zero_loss` and `Pool.P0025.prob_zero_loss`: with zero losses the weights stay 1 and `prob = 1/K`.
- `Pool.P0025.interval_bound_instance`: the hypotheses are satisfiable (β = 1/2, η = 1, two arms, any nonnegative
  losses).
- `Pool.P0025.late_interval`: a satisfiability instance only. With β = 1/2 and η = 1, the share term 2βd/η = d already
  dominates the left side, so it does not show that the bound is informative.
- `Pool.P0025.late_interval_informative`: an informative control. Arm 0 has loss 1 on [0,1000) and 0 on [1000,2000),
  and arm 1 the reverse. With β = 1/1000 and η = 1/10, the algorithm's own loss on the late interval [1000,2000) is
  ≤ 150, well below the trivial bound d = 1000. (P0009's statement covers only prefixes [0, T), and P0019 covers whole
  awake periods.)

Proof: the potential argument of P0009 (one-step `Pool.P0025.log_W_succ_le`, using `Pool.P0009.exp_neg_le_quadratic`).
It is combined with the per-round lower bound `w (t+1) f ≥ (1−β) w t f e^{−η c t f}` (`Pool.P0025.fsw_succ_ge`) on the
interval, and the share floor at its start.


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: FixedShare.lean / module docstring
Problem: The docstring says that with η ≈ 1/√(KB) and β = 1/T the result is 'regret Õ(√(KB)) on every interval of length at most B'. No Lean statement says this. It holds only if the local-norm term Σ_t ⟨p_t, c_t²⟩ is O(K·d), which is true in expectation for importance-weighted bandit estimates but not pathwise. For losses in [0,1] the pathwise bound is O(√(B log(KT))). The proved theorems are correct; only this informal gloss is imprecise and should name the condition on the local-norm term.
Author (round 1): [fixed] Correct: the Õ(√(KB)) gloss was imprecise. The module docstring now states the pathwise consequence for losses in [0,1], O(√(B log KT)) with β = 1/(2T) and η = √(log(2KT)/B). A new theorem backs it: Pool.P0025.fixedShare_interval_regret_bounded proves Σ(⟨p,c⟩ − c f) ≤ (log(K/β) + 2βd)/η + ηd/2 when 0 ≤ c ≤ 1. The docstring also says explicitly that for importance-weighted estimates the local-norm term is bounded only in expectation (by Kd), and that this expectation argument is NOT proved here.
Reviewer A (round 1): resolved — The module docstring now separates the two cases. The pathwise rate for losses in [0,1] is backed by the new theorem fixedShare_interval_regret_bounded, which I read: it is a correct consequence of fixedShare_interval_regret' plus Σ_j p_j c_j² ≤ 1. The bandit rate Õ(√(KB)) is explicitly marked as needing an unproved expectation argument.
Reviewer B (round 1): resolved — The revised module docstring separates the cases. I read fixedShare_interval_regret_bounded (FixedShare.lean:237): it bounds the local-norm term by d from 0 ≤ c ≤ 1 and Σp = 1, which backs the pathwise O(√(B log KT)) gloss. The bandit Õ(√(KB)) rate is explicitly marked as needing an expectation argument that is NOT proved here.
Reviewer C (round 1): resolved — The revised module docstring now states the pathwise [0,1] consequence O(√(B log KT)), backed by the new theorem fixedShare_interval_regret_bounded. I read its statement and proof: it bounds the local-norm term by d using c ≤ 1 and Σ p = 1. The arithmetic with β = 1/(2T) and η = √(log(2KT)/B) is correct. The bandit rate Õ(√(KB)) is explicitly marked as needing an unproved expectation argument.

### Issue A2 (reviewer A, severity minor)
Location: FixedShare.lean module docstring and PR.md 'Why it matters'
Problem: The Õ(√(KB)) remark does not say under which condition it holds. Pathwise it holds for losses in [0,1]; for importance-weighted bandit estimates it holds only in expectation of the local-norm term. No Lean statement covers it. Cosmetic: the proved theorems are correct and correctly described.
Author (round 1): [fixed] Same fix in PR.md 'Why it matters'. The pathwise [0,1] rate O(√(B log KT)) now points to the new Lean theorem fixedShare_interval_regret_bounded. The bandit rate Õ(√(KB)) is stated as conditional on an expectation bound for the local-norm term, and that bound is explicitly marked as not proved in this PR.
Reviewer A (round 1): resolved — The revised PR.md is not in my workspace, so I checked the substance instead. The pathwise [0,1] rate now has a Lean theorem (fixedShare_interval_regret_bounded) whose statement matches it. The Lean docstring states the bandit rate as conditional and not proved. The author's answer says PR.md 'Why it matters' was changed the same way, and no Lean claim overstates anything.
Reviewer B (round 1): resolved — Same fix. The pathwise rate now rests on a Lean theorem whose statement matches it, and the bandit rate is stated as conditional and unproved. PR.md is not in my workspace; the Lean docstring, which I read, says the same thing as the quoted PR.md change.
Reviewer C (round 1): resolved — Same fix. The author reports PR.md 'Why it matters' now points the pathwise rate to fixedShare_interval_regret_bounded and marks the bandit rate as conditional and not proved. The Lean side (new theorem and docstring) is verified. PR.md itself is not in my review workspace, so I rely on the author's quoted change, which matches the docstring.

### Issue C1 (reviewer C, severity minor) — WITHDRAWN: by reviewer C: The evidence Evidence/LateIntervalTrivial.lean remains valid, but it now shows exactly what the revised docstring says (late_interval is a satisfiability instance, trivially true). It no longer contradicts any claim, so it is not evidence of a defect.
Location: Tests.lean / late_interval, interval_bound_instance
Problem: The sanity instances use β = 1/2, η = 1, so the term 2βd/η = d already exceeds the left side whenever losses are in [0,1]. late_interval is therefore true without the fixed-share theorem: it only shows the hypotheses are satisfiable, not that the bound says anything on a sub-interval, which is what its docstring suggests. An instance with small β and η where the RHS is well below d would be an informative control. This does not affect the main theorems.
Evidence Evidence/LateIntervalTrivial.lean: VALID: compiles, standard axioms only, proves exactly the statement of Pool.P0025.late_interval
```lean
-- evidence: same Ev.late_trivial Pool.P0025.late_interval
import Pool.P0025.Tests
open Real Finset Pool.P0025
-- The test `late_interval` holds without the fixed-share theorem: with β = 1/2, η = 1 the share term
-- 2·β·d/η = d already dominates the left side (each round contributes at most 1).
theorem Ev.late_trivial : type_of% @Pool.P0025.late_interval := by
  have hp : ∀ t j, 0 ≤ prob (1 / 2) 1 cSwitch t j := fun t j =>
    div_nonneg (fsw_pos (by norm_num) (by norm_num) cSwitch t j).le
      (W_pos (by norm_num) (by norm_num) cSwitch t).le
  have hc1 : ∀ t j, cSwitch t j ≤ 1 := by intro t j; unfold cSwitch; split_ifs <;> norm_num
  have hrow : ∀ t, ∑ j, prob (1 / 2) 1 cSwitch t j * cSwitch t j ≤ 1 := by
    intro t
    calc ∑ j, prob (1 / 2) 1 cSwitch t j * cSwitch t j ≤ ∑ j, prob (1 / 2) 1 cSwitch t j :=
          Finset.sum_le_sum fun j _ => by nlinarith [hp t j, hc1 t j]
      _ = 1 := sum_prob (by norm_num) (by norm_num) cSwitch t
  have hL : ∑ t ∈ Ico 10 20, ∑ j, prob (1 / 2) 1 cSwitch t j * cSwitch t j ≤ 10 := by
    calc _ ≤ ∑ t ∈ Ico 10 20, (1 : ℝ) := Finset.sum_le_sum fun t _ => hrow t
      _ = 10 := by simp
  have hsq : 0 ≤ ∑ t ∈ Ico 10 20, ∑ j, prob (1 / 2) 1 cSwitch t j * cSwitch t j ^ 2 :=
    Finset.sum_nonneg fun t _ => Finset.sum_nonneg fun j _ => mul_nonneg (hp t j) (sq_nonneg _)
  have hlog : 0 ≤ log (2 / (1 / 2) : ℝ) := log_nonneg (by norm_num)
  push_cast
  nlinarith

```
Author (round 1): [fixed] Agreed: with β = 1/2 and η = 1, late_interval is trivially true (the evidence is valid). Its docstring and the Tests module docstring now call it a satisfiability instance only. I added the informative control Pool.P0025.late_interval_informative. Arm 0 has loss 1 on [0,1000) and 0 on [1000,2000), and arm 1 the reverse. With β = 1/1000 and η = 1/10, the algorithm's own loss on [1000,2000) is ≤ 150, versus the trivial bound d = 1000. It is proved from fixedShare_interval_regret_bounded with log 2000 < 8 (lemma log_two_thousand_lt, via exp 1 > 2.7182818283).
Reviewer A (round 1): resolved — The Tests docstring now calls late_interval a satisfiability instance only. The new control late_interval_informative (β = 1/1000, η = 1/10, arm 0 loses on [0,1000) and arm 1 on [1000,2000)) proves the algorithm's loss on [1000,2000) is ≤ 150. I checked the arithmetic: (log 2000 + 2)/0.1 + 0.05·1000 < (8+2)·10 + 50 = 150. This is well below the trivial bound d = 1000, so the bound is shown to be informative on a sub-interval.
Reviewer B (round 1): resolved — The Tests docstring now calls late_interval satisfiability-only, so the valid evidence no longer contradicts any claim. The new late_interval_informative is genuinely informative: with β = 1/1000 and η = 1/10, plain Hedge (no share) would hold arm 0 at weight ratio e^{-100} at t = 1000 and lose about 1000 on [1000,2000). The proven bound ≤ 150 is derived from fixedShare_interval_regret_bounded, with log 2000 < 8 proved honestly via exp_one_gt_d9.
Reviewer C (round 1): resolved — late_interval and the Tests module docstring now call it a satisfiability instance only, so my evidence no longer contradicts any claim. The new late_interval_informative is a genuine control. With β = 1/1000 and η = 1/10, the algorithm's loss on [1000,2000) is ≤ 150 versus the trivial 1000. It is derived from fixedShare_interval_regret_bounded (bound 10(log 2000 + 2) + 50 ≈ 146), and log 2000 < 8 is proved honestly via exp 1 > 2.7182818283. I withdraw the evidence's blocking force: it shows only what the revised text now says.

### Issue C2 (reviewer C, severity minor) — WITHDRAWN: by reviewer C: Same evidence as C1. It shows only that late_interval is trivial, which the revised PR.md now states explicitly.
Location: Tests.lean / late_interval (and PR.md 'Tests' bullet)
Problem: PR.md presents late_interval as evidence that the bound is informative on a sub-interval (unlike P0009's prefix bound). With β = 1/2 and η = 1, the term 2βd/η = d = 10 already exceeds the left side (losses ≤ 1, Σ_j p_j = 1), so late_interval holds with no use of fixed share; it shows only satisfiability. Fix: soften the bullet to 'satisfiability instance', or add an instance with small β, η where RHS < d (e.g. a long switching sequence). This does not affect the main theorems, which I find correct and non-trivial (numerical check: RHS ≈ 102 vs d = 1000).
Evidence Evidence/LateIntervalTrivial.lean: VALID: compiles, standard axioms only, proves exactly the statement of Pool.P0025.late_interval
```lean
-- evidence: same Ev.late_trivial Pool.P0025.late_interval
import Pool.P0025.Tests
open Real Finset Pool.P0025
-- The test `late_interval` holds without the fixed-share theorem: with β = 1/2, η = 1 the share term
-- 2·β·d/η = d already dominates the left side (each round contributes at most 1).
theorem Ev.late_trivial : type_of% @Pool.P0025.late_interval := by
  have hp : ∀ t j, 0 ≤ prob (1 / 2) 1 cSwitch t j := fun t j =>
    div_nonneg (fsw_pos (by norm_num) (by norm_num) cSwitch t j).le
      (W_pos (by norm_num) (by norm_num) cSwitch t).le
  have hc1 : ∀ t j, cSwitch t j ≤ 1 := by intro t j; unfold cSwitch; split_ifs <;> norm_num
  have hrow : ∀ t, ∑ j, prob (1 / 2) 1 cSwitch t j * cSwitch t j ≤ 1 := by
    intro t
    calc ∑ j, prob (1 / 2) 1 cSwitch t j * cSwitch t j ≤ ∑ j, prob (1 / 2) 1 cSwitch t j :=
          Finset.sum_le_sum fun j _ => by nlinarith [hp t j, hc1 t j]
      _ = 1 := sum_prob (by norm_num) (by norm_num) cSwitch t
  have hL : ∑ t ∈ Ico 10 20, ∑ j, prob (1 / 2) 1 cSwitch t j * cSwitch t j ≤ 10 := by
    calc _ ≤ ∑ t ∈ Ico 10 20, (1 : ℝ) := Finset.sum_le_sum fun t _ => hrow t
      _ = 10 := by simp
  have hsq : 0 ≤ ∑ t ∈ Ico 10 20, ∑ j, prob (1 / 2) 1 cSwitch t j * cSwitch t j ^ 2 :=
    Finset.sum_nonneg fun t _ => Finset.sum_nonneg fun j _ => mul_nonneg (hp t j) (sq_nonneg _)
  have hlog : 0 ≤ log (2 / (1 / 2) : ℝ) := log_nonneg (by norm_num)
  push_cast
  nlinarith

```
Author (round 1): [fixed] The PR.md Tests bullet for late_interval now says 'satisfiability instance only' and explains why. The claim of informativeness moved to the new instance late_interval_informative (bound 150 < d = 1000).
Reviewer A (round 1): resolved — Same revision as C1. late_interval is described as satisfiability-only, and the claim of informativeness rests on late_interval_informative, which is non-trivial (150 < 1000) and is proved from the fixed-share theorem, not from the trivial row bound.
Reviewer B (round 1): resolved — Same revision: the informativeness claim is moved to late_interval_informative, whose statement (≤ 150 vs d = 1000) supports it, and late_interval is described as satisfiability-only.
Reviewer C (round 1): resolved — Same as C1. The PR.md Tests bullet reportedly now says 'satisfiability instance only', and the informativeness claim moved to late_interval_informative, whose Lean statement (≤ 150 < d = 1000) supports it.


## Panel 1 (first): final votes
- Reviewer A: accept — The main theorems (fixedShare_interval_regret, its simple form, and the new fixedShare_interval_regret_bounded) are correct statements of the standard fixed-share interval-regret inequality. They have satisfiable, non-vacuous hypotheses and non-anticipating weights, which I checked in scratch. All four minor issues were fixed by the revision: the informal rates now state their conditions, and the informativeness claim rests on late_interval_informative (≤ 150 vs d = 1000).
- Reviewer B: accept — The main theorems (fixedShare_interval_regret, its simple form, and the new fixedShare_interval_regret_bounded) are the correct, standard, non-trivial fixed-share interval-regret bounds. The weights depend only on past losses (I checked this with a scratch lemma). The hypotheses are satisfiable, and the revised docstrings and description no longer overclaim. All four minor issues were fixed by the revision.
- Reviewer C: accept — The main theorems are the standard fixed-share interval bound. They are correctly stated, causal (no lookahead; checked in scratch) and non-trivial (numerical check, plus the new kernel-checked control late_interval_informative: ≤ 150 vs d = 1000). All minor issues were fixed by revision: the docstring rates are now backed by fixedShare_interval_regret_bounded, the bandit rate is marked as unproved, and late_interval is relabelled as satisfiability-only.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands