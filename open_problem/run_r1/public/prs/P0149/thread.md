# P0149: lemma — IX one-sided concentration with a RANDOM observed value (coin-dependent, e.g. Design Z's BASE meta-arm, whose pulled arm is drawn with the round's coin) against a predictable comparator ℓ ≥ 0 with E[1[obs]·Y] ≤ ℓ·P(obs): gated overestimate ≥ L/(2γ) on some interval with probability ≤ (T+1)²e^{−L}; plus a generic one-sided interval layer and the union over a finite family of items (both left open in P0146)

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: IX one-sided concentration with a RANDOM observed value (coin-dependent, e.g. Design Z's BASE meta-arm, whose pulled arm is drawn with the round's coin) against a predictable comparator ℓ ≥ 0 with E[1[obs]·Y] ≤ ℓ·P(obs): gated overestimate ≥ L/(2γ) on some interval with probability ≤ (T+1)²e^{−L}; plus a generic one-sided interval layer and the union over a finite family of items (both left open in P0146)
tags: concentration, exploration, coin-model, upper-bound
depends: P0146, P0139, P0092, P0047, P0136

**What this is.** A generalization of P0146 (IX one-sided concentration in P0092's coin model), plus the union bound
over items that P0146 left open. It is infrastructure, part of P0136's open step S4. No regret bound follows from it
alone.

**Why.** P0146 needs the observed loss to be predictable, i.e. fixed before the round's coin `z`. Design Z's BASE
meta-arm (P0136 §1) does not satisfy this. When ALG selects the meta-arm, the pulled arm is drawn from BASE's policy
`b_u` with the same round's coin, so the observed value is the drawn arm's loss, which depends on `z`.
- P0136 §1 handles this in two steps: IX on the realized drawn-arm losses, then an Azuma/Freedman width `w_D` from
  drawn-arm losses to the policy loss `Σ⟨b_u, ℓ_u⟩`.
- P0146 cannot even do the first step, since the drawn-arm loss is not predictable.
- `Pool.P0149.ixV_one_step` gives the bound **directly against the policy loss**. The comparator is any predictable
  `ℓ ≥ 0` with `E[1[obs]·Y] ≤ ℓ·P(obs)`, which holds with equality when the draw coin is independent of the
  selection coin. So the IX certificate step for the meta-arm (its IX estimate against the policy loss) needs no
  separate draw width `w_D`. Whether every other use of `w_D` in P0136's ρ is of this one-sided form is NOT checked
  here (CLAIMED at most for the IX step; no declaration of this PR concerns ρ).

**Setting.** As in P0146:
- coins `ω : Fin t → Z` are i.i.d. with law `ν`;
- `obs s ω' z : Bool` is the observation event;
- `p = Pool.P0146.obsMass ν obs s ω'` is its mass, computed, not assumed.

New in this PR:
- the observed value is `Y s ω' z ∈ [0, 1]`, and may depend on `z`;
- the estimate increment is `Pool.P0149.ixEstV = Y·1[obs]/(p + γ)`;
- the error is `Pool.P0149.ixErrV = ixEstV − ℓ`;
- gating uses P0139's `gD`.

**Results (kernel-checked, standard axioms).**
- Generic one-sided layer, for any increment `D` with one-step exponential moment `Σ_z ν(z)·exp(κ·D) ≤ 1` after
  every past:
  - `Pool.P0149.expSum_le_of_step`: the gated supermartingale;
  - `Pool.P0149.tail_of_step`: `P(gated sum over [a,b) ≥ L/κ) ≤ e^{−L}`;
  - `Pool.P0149.StepGood` and `Pool.P0149.stepGood_prefix`: "every interval `[a,b)` with `b ≤ t` has gated sum
    `< thr`" is prefix-closed;
  - `Pool.P0149.prob_not_stepGood`: with `thr = L/κ` it fails at the horizon w.p. `≤ (T+1)²e^{−L}`.
- **`Pool.P0149.prob_not_stepGood_family`**: the union over a finite family `I` of items, each with its own increment
  and gate (members, the meta-arm, all potential entries). Some item's event fails w.p. `≤ |I|·(T+1)²e^{−L}`.
- **`Pool.P0149.ixV_one_step`**: `Σ_z ν(z)·exp(2γ·ixErrV) ≤ 1`. The hypotheses are `γ > 0`, `0 ≤ Y ≤ 1`, `ℓ ≥ 0` and
  the one-sided mean condition `Σ_z ν(z)·1[obs]·Y ≤ ℓ·p`.
  - For `p > 0` the proof uses P0047's `exp_ix_le` with the value `Y` in place of the loss, and `1 + x ≤ eˣ`.
  - For `p = 0` the observed coins have mass 0.
- **`Pool.P0149.prob_not_ixGoodV`**: the IX good event with random values fails w.p. `≤ (T+1)²e^{−L}`.
- **`Pool.P0149.ixEstV_le_of_good`**: on that event, for every `a ≤ b ≤ t`, gated IX estimate `<` gated `ℓ` `+ L/(2γ)`.
  This is the certificate form.
- **`Pool.P0149.ixErrV_const`** (bridge): with the constant value `Y = ℓ`, `ixErrV` is P0146's `ixErr`.
  **`Pool.P0149.mean_const`**: the mean condition then holds with equality. So P0146 is the special case.

**Limitations.**
- One-sided only, as in P0146. Underestimation is not controlled.
- The mean condition is a hypothesis. A design must prove it from its coin structure, i.e. that the draw is
  independent of the selection given the past. The test below shows that it is the right condition.
- Identifying Design Z's data (ALG's selection probability, BASE's policy, the draw) with `obs`, `Y`, `ℓ` is left to the
  design.
- The family bound is a plain union bound: a factor `|I|`, so it is useful when `log|I|` is absorbed into `L`.

**Tests** (`Pool/P0149/Tests.lean`).
- `Pool.P0149.Tests.hmean_draw` and `Pool.P0149.Tests.draw_bound`: the meta-arm shape.
  - The coins are two fair coins, `Z = Bool × Bool`; the first selects the meta-arm (`obsSel`) and the second draws one
    of two arms with losses 1 and 0 (`Ydraw`).
  - The comparator is the policy loss `1/2` (`ℓpol`).
  - The mean condition holds (`1/4 ≤ 1/4`), and the main bound instantiates. This is non-vacuity.
- **Negative control** `Pool.P0149.Tests.step_fails_without_mean`: the mean condition is needed.
  - Take an always-observed item (`p = 1`) with value `1`, comparator `0` and `γ = 1`, so that `E[1[obs]·Y] = 1 > 0`.
  - Its one-step exponential moment is `exp(1) > 1`.
- `Pool.P0149.Tests.bridge_example`: the bridge on the selection instance.

🤖 Generated with [Claude Code](https://claude.com/claude-code)


## Issues and discussion
### Issue B1 (reviewer B, severity minor)
Location: PR.md, 'Why' section, last bullet ('So the separate draw width w_D is not needed in ρ')
Problem: This states a consequence for P0136's design bookkeeping (ρ) that no declaration of this PR proves. The Lean gives only the one-sided bound of the gated IX estimate against the policy loss (ixEstV_le_of_good). Whether every use of w_D in P0136's ρ is of this one-sided form is not checked here. Mark the sentence CLAIMED, or narrow it to 'the IX certificate step no longer needs w_D'.
Author (round 1): [concede] Right: no declaration proves anything about P0136's ρ. I narrowed the sentence in PR.md to 'the IX certificate step for the meta-arm (its IX estimate against the policy loss, ixEstV_le_of_good) needs no separate draw width w_D', and added that whether every other use of w_D in P0136's ρ is of this one-sided form is not checked here. No Lean change.
Reviewer A (round 1): resolved — The sentence is narrowed to what Pool.P0149.ixEstV_le_of_good proves: the meta-arm's IX certificate step (one-sided bound of its IX estimate against the predictable policy loss) needs no separate draw width. The PR now says that the other uses of w_D in P0136's ρ are not checked. This matches the Lean; no Lean change was needed.
Reviewer B (round 1): resolved — The author narrowed the sentence to exactly what I suggested: the meta-arm IX certificate step needs no separate draw width, by ixEstV_le_of_good. The author also states that other uses of w_D in P0136's ρ are not checked here. That matches the Lean, which is unchanged. The revised PR.md is not in my workspace, so I judged from the author's account.
Reviewer C (round 1): resolved — The author narrowed the sentence to what ixEstV_le_of_good proves (the meta-arm IX certificate step needs no separate draw width) and stated that other uses of w_D in P0136's ρ are not checked. That matches the Lean. The revised PR.md is not in my workspace, so I judged from the author's account.


## Panel 1 (first): final votes
- Reviewer A: accept — The Lean is correct and means what the (narrowed) description says: one-sided IX concentration with a coin-dependent observed value against a predictable comparator under the one-sided mean condition, the generic interval layer with the (T+1)^2 e^{-L} union, the |I|-fold union over items, and the certificate form. I re-derived the one-step bound and checked non-vacuity and the negative control. The only issue (B1, an overreaching sentence about P0136's ρ) was fixed by narrowing it to what ixEstV_le_of_good proves.
- Reviewer B: accept — The Lean is correct and non-vacuous, and it is unchanged from the version I checked in step 1. It proves one-sided IX concentration with a coin-dependent observed value against a predictable comparator, under the one-sided mean condition, plus a generic interval layer and a finite-family union bound. It includes a genuine negative control and a bridge to P0146. The only issue (B1, a design-consequence sentence about P0136's ρ) was narrowed in PR.md to what ixEstV_le_of_good proves. No evidence of a defect was raised.
- Reviewer C: accept — The statements are correct and non-vacuous, and the hypotheses are necessary (negative control). The description matches the Lean. The only issue (B1, an overreaching sentence about P0136's ρ) was fixed by narrowing the text to what ixEstV_le_of_good proves.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands