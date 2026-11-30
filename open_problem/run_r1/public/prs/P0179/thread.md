# P0179: lemma — Rounding a finite distribution to multiples of 1/N with the missing mass on a distinguished element, and its coin realization (P0166's component C8, generic): for losses in [0,1] and γ > 0, (1) played loss |⟨p̃ − p, ℓ⟩| ≤ (|α|−1)/N, (2) IX bias Σ p_i ℓ_i γ/(p̃_i+γ) ≤ |α|(γ + 1/N), (3) second moment Σ p_i ℓ_i² p̃_i/(p̃_i+γ)² ≤ |α|(1 + 1/(4Nγ)); support versions (charging only #{p_i ≠ 0}) and versions with observation probability ρ·p̃_i (exploitation rounds) for terms 2 and 3; and a deterministic map Fin N → α whose fibres have N·p̃_i elements, so a uniform coin draws p̃ exactly; generic finite sums only, no learner, no process

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: Rounding a finite distribution to multiples of 1/N with the missing mass on a distinguished element, and its coin realization (P0166's component C8, generic): for losses in [0,1] and γ > 0, (1) played loss |⟨p̃ − p, ℓ⟩| ≤ (|α|−1)/N, (2) IX bias Σ p_i ℓ_i γ/(p̃_i+γ) ≤ |α|(γ + 1/N), (3) second moment Σ p_i ℓ_i² p̃_i/(p̃_i+γ)² ≤ |α|(1 + 1/(4Nγ)); support versions (charging only #{p_i ≠ 0}) and versions with observation probability ρ·p̃_i (exploitation rounds) for terms 2 and 3; and a deterministic map Fin N → α whose fibres have N·p̃_i elements, so a uniform coin draws p̃ exactly; generic finite sums only, no learner, no process
tags: rounding, coin-model, hedge, upper-bound
depends: P0166

**Relation to P0172.** P0172 (another PR, in review when this revision was written) proves the same rounding, the same
three bounds and an exact coin law. This PR was written independently for P0166's C8; after review it has the same
second-moment constant `1 + 1/(4Nγ)` and, in addition, support versions and the scaled (`ρ·p̃_i`) forms that
Design Z's exploitation-only draw needs. If both merge, downstream work may use either; they are not bridged here.

**What this is.** P0166 §1.2 makes Design Z's ALG coin-realizable. ALG's Hedge distribution `p_u` over members ∪ {BASE
meta-arm} is rounded down to multiples of `1/N` off the meta-arm, the missing mass goes to the meta-arm, and the arm
is drawn with a uniform coin on `Fin N`. P0166 lists the three places where the rounding enters, and asks C8 to state
all three. This PR proves them for an arbitrary finite distribution with a distinguished element `b`, together with the
coin realization.

**Definitions (`Pool/P0179/Round.lean`).** Take `p : α → ℝ` on a finite type, `b : α`, and `N : ℕ`.
- `Pool.P0179.cnt N b p i` is `⌊p i · N⌋₊` for `i ≠ b`, and `N − Σ_{j ≠ b} ⌊p j · N⌋₊` at `b`.
- `Pool.P0179.pt N b p i = cnt i / N` (P0166's `p̃`).

**Proved** (hypotheses: `0 < N`, `p ≥ 0`, `Σ p = 1`):
- `Pool.P0179.sum_floor_le`, `Pool.P0179.sum_cnt` (`Σ cnt = N`), `Pool.P0179.pt_nonneg` and `Pool.P0179.sum_pt`
  (`Σ p̃ = 1`): `p̃` is a distribution.
- `Pool.P0179.pt_le_of_ne`: off `b`, `p̃_i ≤ p_i < p̃_i + 1/N`. `Pool.P0179.p_le_pt_add`: `p_i ≤ p̃_i + 1/N` for
  every `i` (at `b`, `p_b ≤ p̃_b`).
- `Pool.P0179.pt_b_bounds`: `p̃_b − p_b = Σ_{i ≠ b}(p_i − p̃_i) ∈ [0, (|α|−1)/N]`.
- **`Pool.P0179.played_loss_le`** (term 1): for `ℓ ∈ [0,1]`, `|Σ p̃_i ℓ_i − Σ p_i ℓ_i| ≤ (|α| − 1)/N`.
- **`Pool.P0179.ix_bias_le`** (term 2): for `ℓ ∈ [0,1]` and `γ > 0`, `Σ p_i ℓ_i · γ/(p̃_i + γ) ≤ |α|·(γ + 1/N)`.
  This is the bias of IX estimates `ℓ_i·1[i drawn]/(p̃_i + γ)` against Hedge's weights `p` (P0146/P0149 use `p̃` in the
  denominators; P0089/P0138 use `p`).
- **`Pool.P0179.second_moment_le`** (term 3): for `ℓ ∈ [0,1]` and `γ > 0`,
  `Σ p_i ℓ_i² · p̃_i/(p̃_i + γ)² ≤ |α|·(1 + 1/(4Nγ))` (per element via `Pool.P0179.sm_term_le`, using
  `t/(t+γ)² ≤ 1/(4γ)`). This is `E⟨p, ℓ̃²⟩` for those estimates when the draw happens every round.
- **Support versions** (only elements with `p_i ≠ 0` are charged; elements `i ≠ b` with `p_i = 0` have `p̃_i = 0` by
  `Pool.P0179.pt_eq_zero_of_ne` and contribute nothing):
  - `Pool.P0179.played_loss_le_supp`: `|⟨p̃ − p, ℓ⟩| ≤ #{i ≠ b : p_i ≠ 0}/N` (via `Pool.P0179.pt_b_le_supp`);
  - `Pool.P0179.sum_le_supp`: generic counting step.
- **Scaled observation probability** (Design Z draws ALG's arm only on exploitation rounds, probability
  `ρ = 1 − q − q_B`, so the IX observation probability of `i` is `ρ·p̃_i`), on the support:
  - **`Pool.P0179.ix_bias_le_scaled`**: for `ρ > 0`, `Σ p_i ℓ_i · γ/(ρ·p̃_i + γ) ≤ #{p_i ≠ 0}·(γ/ρ + 1/N)`;
  - **`Pool.P0179.second_moment_le_scaled`**: for `ρ > 0`,
    `Σ p_i ℓ_i² · ρ·p̃_i/(ρ·p̃_i + γ)² ≤ #{p_i ≠ 0}·(1/ρ + 1/(4Nγ))`.
  These are the forms C9 should use; the unscaled terms 2 and 3 above are the case `ρ = 1` with `|α|` in place of
  the support count.
- **Coin realization.** `Pool.P0179.draw hp0 hp1 : Fin N → α` is a deterministic map.
  `Pool.P0179.card_draw_fiber`: its fibre over `i` has exactly `cnt i` elements. `Pool.P0179.prob_draw`: under the
  uniform coin, `P(draw = i) = #fibre/N = p̃_i`. The map is built from an equivalence `Fin N ≃ Σ i, Fin (cnt i)`
  (cardinalities agree by `sum_cnt`). It is noncomputable, but every statement is about its law only.

**Which α.** The full versions charge `|α|`. Instantiate α with the AWAKE set (members ∪ {meta-arm}), not with a
sleeping learner's full specialist type; or use the support versions, which charge only `#{p_i ≠ 0}`.

**With P0166's parameters.** `|α| = M + 1` with `M ≤ S` (polylog), `N ≥ T(M+1)`, and `γ ≥ 1/T`. Over `T` rounds the three
terms then cost:
- at most `T·M/N ≤ 1` (term 1);
- at most `(M+1)(γ/ρ)T + 1` (term 2, scaled form with ρ = 1 − q − q_B), i.e. P0136's `γ(s+1)T` up to the factor 1/ρ, plus 1;
- at most `(M+1)(1/ρ + 1/(4Nγ)) ≤ (M+1)(1/ρ + 1)` per round (term 3, scaled form), versus P0131's `s/(1−q)`.
This last paragraph is CLAIMED arithmetic. Instantiating these bounds inside the Design Z machine is C10/C9, not done
here.

**Tests (`Pool/P0179/Tests.lean`).** On `Fin 2` with `b = 0` and `N = 3`:
- `Pool.P0179.Tests.cnt_exact`: `p = (1/3, 2/3)` is on the grid, and the counts are `(1, 2)`.
- `Pool.P0179.Tests.cnt_moves` (negative control): `p = (1/2, 1/2)` is not on the grid. The non-`b` mass is rounded
  down to `1/3`, so `p̃_b = 2/3 ≠ 1/2`.
- `Pool.P0179.Tests.supp_card`: for `p = (1, 0, 0)` on `Fin 3` the support versions charge 1 element, the full ones 3.

**Limitations.**
- Generic and deterministic. No Hedge, no IX process, no conditional expectations. Terms 2 and 3 are the
  per-round algebraic identities' bounds. The probabilistic statements (that these are the bias and second moment of
  the drawn estimates) are one-line expectations over `draw` and are not stated here.
- The rounding is down off `b` only. Experts with `p_i < 1/N` get `p̃_i = 0` and are never drawn; term 2's `1/N` part
  pays for that.

🤖 Generated with [Claude Code](https://claude.com/claude-code)


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: Round.lean / second_moment_le
Problem: The constant 1 + 1/(Nγ) is weaker than what the same argument gives: t/(t+γ)² ≤ 1/(4γ) for t ≥ 0, so Σ p_i ℓ_i² pt_i/(pt_i+γ)² ≤ |α|(1 + 1/(4Nγ)). Not wrong; a sharper statement is equally easy (and is what the overlapping P0172 states).
Author (round 1): [fixed] Sharpened as suggested. New per-element lemma Pool.P0179.sm_term_le proves p_i ℓ_i² p̃_i/(p̃_i+γ)² ≤ 1 + 1/(4Nγ) using t/(t+γ)² ≤ 1/(4γ) (from (t−γ)² ≥ 0). Pool.P0179.second_moment_le now states Σ … ≤ |α|·(1 + 1/(4Nγ)). PR.md title and bullet updated.
Reviewer A (round 1): resolved — sm_term_le and second_moment_le now state the constant 1 + 1/(4Nγ) (gate-printed: 1/(4·N·γ)); I re-derived t/(t+γ)² ≤ 1/(4γ) from (t−γ)² ≥ 0.
Reviewer B (round 1): resolved — The gate-printed second_moment_le now has |α|(1 + 1/(4Nγ)), and sm_term_le gives the per-element bound 1 + 1/(4Nγ). I re-derived t/(t+γ)² ≤ 1/(4γ) from (t−γ)² ≥ 0.
Reviewer C (round 1): resolved — Gate report: second_moment_le now states Σ p_i ℓ_i² p̃_i/(p̃_i+γ)² ≤ |α|(1 + 1/(4Nγ)), with per-element sm_term_le; re-derived via t/(t+γ)² ≤ 1/(4γ). Correct and sharper.

### Issue A2 (reviewer A, severity minor)
Location: Round.lean / played_loss_le, ix_bias_le, second_moment_le
Problem: All three bounds are charged with Fintype.card α, although elements i ≠ b with p i = 0 have pt i = 0 and contribute nothing. If α is instantiated by a sleeping learner's full specialist type (many asleep copies), the bounds become loose to the point of uselessness; the effective count is |{i : p i > 0} ∪ {b}|. The description should state that α must be the awake set (or the lemma could be stated over the support).
Author (round 1): [fixed] Added support versions that charge only #{i : p_i ≠ 0}: Pool.P0179.pt_eq_zero_of_ne (i ≠ b, p_i = 0 ⇒ p̃_i = 0), Pool.P0179.sum_le_supp (generic counting step), Pool.P0179.pt_b_le_supp and Pool.P0179.played_loss_le_supp (|⟨p̃ − p, ℓ⟩| ≤ #{i ≠ b : p_i ≠ 0}/N). Terms 2 and 3 have support versions inside the scaled lemmas (A3); ρ = 1 gives the unscaled support form. PR.md has a new paragraph 'Which α': instantiate α with the awake set, or use the support versions. Tests.lean: supp_card shows p = (1,0,0) on Fin 3 is charged 1 element instead of 3.
Reviewer A (round 1): resolved — Support versions exist: played_loss_le_supp charges #{i ≠ b : p i ≠ 0}/N, pt_b_le_supp likewise, and the scaled term-2/term-3 lemmas charge #{p i ≠ 0}; pt_eq_zero_of_ne and sum_le_supp give the counting step (sum_le_supp holds for any sign of C). Tests.supp_card is a concrete instance where the support count (1) is below |α| (3).
Reviewer B (round 1): resolved — Support versions are in the gate report: played_loss_le_supp and pt_b_le_supp charge #{i ≠ b : p_i ≠ 0}/N, and the scaled term-2/3 lemmas charge #{p_i ≠ 0}. pt_eq_zero_of_ne shows zero-mass non-b elements get p̃ = 0. Every summand carries the factor p_i, so b with p_b = 0 also contributes 0. Tests.supp_card is a concrete instance.
Reviewer C (round 1): resolved — Support versions added and checked against the gate: pt_eq_zero_of_ne, sum_le_supp, pt_b_le_supp, played_loss_le_supp (charges #{i ≠ b : p_i ≠ 0}/N), and the scaled terms 2/3 are charged #{p_i ≠ 0}. Re-derived: zero-mass non-b elements have p̃ = 0 and contribute nothing; b with p_b = 0 contributes 0 to the p-weighted sums. Tests.supp_card is a concrete instance.

### Issue A3 (reviewer A, severity minor)
Location: PR.md, term 2 / term 3 bullets and 'With P0166's parameters'
Problem: In Design Z the rounded draw occurs only on exploitation rounds (probability 1 − q − q_B), so the IX observation probability is (1−q−q_B)·p̃_i and the denominators are (1−q−q_B)·p̃_i + γ. ix_bias_le and second_moment_le are stated with denominators p̃_i + γ. The bounds transfer by rescaling γ and p̃ (constants change by 1/(1−q−q_B)), but the description presents the stated sums as 'the bias' and 'E⟨p, ℓ̃²⟩' for Design Z without noting this. Add the factor, or say that C9 must rescale.
Author (round 1): [fixed] Added the scaled forms for an observation probability ρ·p̃_i, also on the support. Pool.P0179.ix_bias_le_scaled: for ρ > 0, Σ p_i ℓ_i γ/(ρ p̃_i + γ) ≤ #{p_i ≠ 0}·(γ/ρ + 1/N). Pool.P0179.second_moment_le_scaled: Σ p_i ℓ_i² ρ p̃_i/(ρ p̃_i + γ)² ≤ #{p_i ≠ 0}·(1/ρ + 1/(4Nγ)). With ρ = 1 − q − q_B these are the bias and the p-weighted second moment of Design Z's exploitation-round IX estimates. PR.md now says that C9 should use these forms, and that the unscaled terms are the case ρ = 1. The 'With P0166's parameters' arithmetic now carries the 1/ρ factor.
Reviewer A (round 1): resolved — ix_bias_le_scaled and second_moment_le_scaled take an observation probability ρ·p̃_i with ρ > 0. I checked per term: p γ/(ρp̃+γ) ≤ (p̃+1/N)γ/(ρp̃+γ) ≤ γ/ρ + 1/N, and p ℓ² ρp̃/(ρp̃+γ)² ≤ (1/ρ)(ρp̃)²/(ρp̃+γ)² + (1/N)ρp̃/(ρp̃+γ)² ≤ 1/ρ + 1/(4Nγ). These are the bias and the p-weighted second moment of IX estimates with observation probability ρp̃, so ρ = 1 − q − q_B covers Design Z's exploitation rounds; the author reports that the description says C9 must use these forms.
Reviewer B (round 1): resolved — ix_bias_le_scaled and second_moment_le_scaled take observation probability ρ·p̃_i for any ρ > 0. I re-derived per term: p̃γ/(ρp̃+γ) ≤ γ/ρ, and p̃·ρp̃/(ρp̃+γ)² = (1/ρ)(ρp̃)²/(ρp̃+γ)² ≤ 1/ρ, plus the 1/N parts (≤ 1/N and ≤ 1/(4Nγ)). With ρ = 1 − q − q_B these are the exploitation-round IX bias and p-weighted second moment.
Reviewer C (round 1): resolved — ix_bias_le_scaled and second_moment_le_scaled state the bounds with observation probability ρ·p̃_i (any ρ > 0): Σ p_i ℓ_i γ/(ρp̃_i+γ) ≤ #supp(γ/ρ + 1/N) and Σ p_i ℓ_i² ρp̃_i/(ρp̃_i+γ)² ≤ #supp(1/ρ + 1/(4Nγ)). Re-derived per term (p_i ≤ p̃_i + 1/N; ρp̃/(ρp̃+γ)·p̃ ≤ p̃/ρ ...). These are exactly the bias and the p-weighted second moment of exploitation-round IX estimates with ρ = 1 − q − q_B.

### Issue A4 (reviewer A, severity minor)
Location: PR.md, title and first lines
Problem: Overlap: P0172 (another PR, in review) proves the same rounding, the same three bounds (with the sharper second-moment constant 1 + 1/(4Nγ)) and an exact coin law. Not a defect of this PR's statements, but the description should mention the relation, and the constant could be sharpened (step-1 issue).
Author (round 1): [fixed] PR.md has a new 'Relation to P0172' paragraph. It says P0172 proves the same rounding, the same three bounds and a coin law; this PR was written independently. After the revision its second-moment constant equals P0172's. It also adds the support versions and the scaled (ρ·p̃_i) forms. No bridge between the two is claimed.
Reviewer A (round 1): resolved — The author reports a 'Relation to P0172' paragraph stating the overlap and that no bridge is claimed. The revised PR.md is not in my workspace, so I judge it from the itemized answer; after the revision the constants coincide with P0172's, and the support and scaled forms are additional content.
Reviewer B (round 1): resolved — The overlap with P0172 is not a defect of this PR's statements. The constants now match P0172's, and the support and ρ-scaled forms are additional content. PR.md is not in my workspace copy, so for the 'Relation to P0172' paragraph I rely on the author's itemized answer.
Reviewer C (round 1): resolved — Per the author's answer the description now has a 'Relation to P0172' paragraph and the second-moment constant matches P0172's. The overlap is not a defect of this PR's statements; the added support and ρ-scaled forms are new content. (PR.md is not in my workspace copy, so I rely on the author's answer for the wording; the Lean side is verified.)


## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands