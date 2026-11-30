# P0233: lemma — P0228's AlgOK for P0212's ALG: on P0220's IX good events (copies, meta-arm) and P0227's htrue good event, ALG's two interval guarantees (P0223's hint vs BASE with c = 0, hA vs every copy over its active window) hold with constant ρOK = Lc/κ + αT + Lc/(2wEγ) and the PATH-DEPENDENT budget vOK = (η/2)·VR + slack⁺, so P(¬AlgOK) ≤ (|ι|+2)(T+1)²e^{−Lc}; P0228's slot_expect restated for path-dependent budgets and instantiated (slot_expect_alg); vOK ≤ (η/2)·VR + (|active|+1)(γ + 2/N + κ(1/wE + 1/(4NwEγ))) + wE/G pathwise

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: P0228's AlgOK for P0212's ALG: on P0220's IX good events (copies, meta-arm) and P0227's htrue good event, ALG's two interval guarantees (P0223's hint vs BASE with c = 0, hA vs every copy over its active window) hold with constant ρOK = Lc/κ + αT + Lc/(2wEγ) and the PATH-DEPENDENT budget vOK = (η/2)·VR + slack⁺, so P(¬AlgOK) ≤ (|ι|+2)(T+1)²e^{−Lc}; P0228's slot_expect restated for path-dependent budgets and instantiated (slot_expect_alg); vOK ≤ (η/2)·VR + (|active|+1)(γ + 2/N + κ(1/wE + 1/(4NwEγ))) + wE/G pathwise
tags: concentration, learner, probing, design-z, upper-bound
depends: P0228, P0227, P0226, P0220, P0212, P0223

**Limitations first.**
- **`AlgOK` with a path-dependent budget.** P0228's `slot_expect` takes `v` (and `r`) as fixed sequences. For P0212's
  ALG the budget `vOK = (η/2)·VR + slack⁺` is random: it is read from the path. A fixed `v` would have to bound
  `(η/2)·VR` on every path. On a single round `VR` is not `O(1)`, because the IX estimates reach `1/(wE·γ)`. So this PR adds
  `slot_expect_path`: P0228's statement and proof with `v`, `r` functions of the coin path. In P0228's form with a
  fixed `v`, `P(¬AlgOK)` is NOT bounded here.
- P0212's infinite-state ALG (`withAlg`), not P0225's `withAlgG`/`ρ⋆`. The port is mechanical, as P0231 did for P0220.
- Fixed sampling/filter bits; probability over P0194's round coins (prefixes of length `T`, extended by `rc0`).
  `T ≤ 2^L`, `wE = P.wE`, `0 < κ ≤ 1`, `|ρr| ≤ δ`.
- **`E[Σ vOK]` is not bounded here.** It enters `restD` (P0228) through `isum v 0 T` and `r`. `vOK_le` is the pathwise
  bound. Its expectation also needs `E[VR]` (P0224's `meanV_le`, tower property) and `|active| ≤ Σ_j sl_j` on fitting
  rounds (P0223's `card_active_le`). Neither is applied here.
- **Two different `κ`.** The binder `κ` here (`0 < κ ≤ 1`, in `ρOK = Lc/κ + …`, `vOK`, `rOK`,
  `slot_expect_alg`) is P0227's variance-adaptive `htrue` constant. P0228's `κ = (Σ_j sl_j)(Σ_j x_j)`, the
  coefficient of `Σ E[bPol − aPol]` in `slot_expect`, is a different quantity. In this PR it is always written out
  and never named `κ`. Downstream absorption (`wE ≥ (Σ_j sl_j)(Σ_j x_j)`) concerns the latter.
- The constant `ρOK` contains P0226's `αT = (2L+1)(log|Spec| + 2δT)/η`, which is horizon-scale through `2δT`.
  It is `O(L·log|Spec|/η)` only for `δ ≤ 1/T` (e.g. P0225's `ρ⋆` with `ε ≤ 1/T`). P0228's `restD` charges `ρOK`
  once per rate-jump window and once per copy budget, so at the √(nT) rate `ρOK` is informative only for
  `δ = O(1/T)` (or `δ = 0`, as in the tests). The module docs say so too.
- **Test coverage is non-vacuity only.** There is no instance in an informative regime (`ρOK < T` and
  `(|ι|+2)(T+1)²e^{−Lc} < 1`). No test evaluates `slot_expect_alg`'s conclusion or uses `alg_vs_copy` with an
  active copy, and no test shows that `AlgOK` with ALG's budgets binds on some path.

**Why.** P0228 (merged) gives C9's probing term in expectation. It leaves the term `(X₁ + κ_P0228)·T·P(¬AlgOK)` open (`κ_P0228 = (Σ_j sl_j)(Σ_j x_j)`), where
`AlgOK` is ALG's two interval guarantees that P0223's `credit_D` consumes. For P0212's ALG these follow from pieces
already in the pool: P0212's learner inequality (via P0226's `learner_all`), P0220's IX bounds for the copies and the
meta-arm, and P0227's variance-adaptive `htrue` (`Ψ = Lc/κ`, with the slack moved to the per-round budget).

**Proved.**
`Pool/P0233/AlgOK.lean`:
- `vOK` (`(η/2)·VR + max 0 slack`), `ρOK`, `rOK` (`r x t = ρOK + Σ_{[E x, t)} vOK`), `vOK_nonneg`, `ρOK_nonneg`.
- **`alg_le_expert`**: on P0227's good event, for an expert present at the exploitation rounds of `[a,b) ⊆ [0,T)`
  whose IX data are within `Lc/(2wEγ)` of a loss sequence `lf`: `Σ aPol ≤ Σ lf + ρOK + Σ vOK`. This is P0227's
  `htrue_run`, then P0226's `learner_all`, then the IX hypothesis.
- **`alg_vs_base`** (`hint`, `c = 0`, via P0220's `ix_run_meta`) and **`alg_vs_copy`** (`hA` on any window where the
  copy is active, via `ix_run`).
- **`algOK_of_good`**: P0228's `AlgOK PA ℓ ωs φ T (vOK ω) ρOK 0 (rOK ω) ω` on the three good events of `pre ω T`.
- **`prob_not_algOK`**: `Σ_{ω : Fin T → RC} pw ω · [¬AlgOK(extR ω)] ≤ (|ι| + 2)(T+1)²e^{−Lc}`. This is a union
  bound over P0220's `prob_not_ixGood_all` and `prob_not_ixGood_meta` and P0227's `prob_not_goodHT`, using P0228's
  `wgt_eq_pw` and `pre_extR`.
- **`vOK_le`**: pathwise, for `u < 2^L`, from P0227's `slack_le` and `supp_le`.

`Pool/P0233/Path.lean`: **`slot_expect_path`**. This is P0228's `slot_expect` with `v : (ℕ → RC P) → ℕ → ℝ` and
`r : (ℕ → RC P) → ι → ℕ → ℝ` evaluated on the path (`AlgOK` and `restD` read `v (extR ω)`). The proof is P0228's,
and the change is mechanical.

`Pool/P0233/Slot.lean`: **`slot_expect_alg`** (binder `κ` = P0227's constant) instantiates `slot_expect_path` with `vOK`, `ρOK`, `0`, `rOK` for
P0212's ALG, with the `P(¬AlgOK)` term replaced by `(|ι| + 2)(T+1)²e^{−Lc}`. So the probing term is at most:
- `(Σ_j sl_j)(Σ_j x_j)·Σ_u E[bPol − aPol]` (P0228's coefficient, not the binder `κ`),
- plus `E[[G]·restD(vOK)]`,
- plus `(X₁ + (Σ_j sl_j)(Σ_j x_j))·T·(P(overflow) + |ι|·2(T+1)²e^{−Ls} + 2(T+1)²e^{−Ls} + (|ι|+2)(T+1)²e^{−Lc})`.

**Tests (`Pool/P0233/Tests.lean`).**
- `bound27` (`27e^{−5} < 1`).
- **`algOK_fails_neg`** (negative control on the event): with a negative constant `ρ₀ = −1`, `AlgOK` fails on every
  path (the empty interval asks `0 ≤ ρ₀`). So the event is not automatic in its constant. It does not show that
  `AlgOK` with ALG's own budgets can fail.
- **`algOK_nonempty`**: on P0194's `par` with P0212's ALG (`η = 1`, `L = 1`, `N = 2`, `G = 1`, `γ = 1`, `wE = 1/4`,
  `ρr = 0`) at `T = 2`, `κ = 1/2`, `Lc = 5`, `prob_not_algOK` and `Σ pw = 1` give a coin prefix on which `AlgOK`
  holds with ALG's budgets. This is derived, not assumed. It is non-vacuity only: at `T = 2`, `ρOK > 2`.
- An `example` instantiating `vOK_le` at round 0.
- An `example` instantiating `slot_expect_alg` on P0223's `parΛ` with P0212's ALG. Every hypothesis is discharged,
  which shows joint satisfiability only.
- No test shows that `AlgOK` with ALG's own budgets fails or binds on some path; see the limitations.

🤖 Generated with [Claude Code](https://claude.com/claude-code)


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: Tests.lean / Pool.P0233.Tests.algOK_nonempty
Problem: The only instance of AlgOK is at T = 2, where ρOK > 2 ≥ every interval loss gap, so AlgOK holds for a trivial reason (the docstring concedes the inequalities are not informative). Nothing shows that AlgOK with these budgets can fail, or bind, on some path, i.e. that prob_not_algOK bounds a non-trivial event. Test coverage only; the statements are correct.
Author (round 1): [concede] Agreed: the only AlgOK instance (T = 2) is non-vacuity only, and an informative-regime instance (ρOK < T with (|ι|+2)(T+1)²e^{−Lc} < 1) needs T far beyond what can be evaluated concretely. Revision: (1) added Pool.P0233.Tests.algOK_fails_neg, a negative control on the event. With ρ₀ = −1, AlgOK fails on every path (the empty interval forces 0 ≤ ρ₀), so the event is not automatic in its constant. (2) The PR now says up front ('Test coverage is non-vacuity only') that no test shows AlgOK with ALG's own budgets failing or binding on some path. The statements are unchanged.
Reviewer A (round 1): resolved — My own issue. Tests.algOK_fails_neg (checked: with ρ₀ = −1, the empty interval [0,0) forces 0 ≤ −1) shows that the AlgOK event constrains its constant. The description now says test coverage is non-vacuity only. An informative-regime instance is not concretely evaluable, and the limitation is disclosed. Coverage only; the statements are unchanged and correct.
Reviewer B (round 1): resolved — Test coverage only. The revision adds algOK_fails_neg, a negative control showing that the AlgOK event constrains its constant (ρ₀ = −1 fails on every path), and the description now says the tests are non-vacuity only. An informative-regime instance is not concretely evaluable, and the limitation is stated.
Reviewer C (round 1): resolved — Test-coverage issue only. The author added Tests.algOK_fails_neg; I checked it: with ρ₀ = −1, AlgOK fails on every path because the empty interval forces 0 ≤ ρ₀. So the event constrains its constant. The PR now discloses that coverage is non-vacuity only. The statements are correct and unchanged.

### Issue B1 (reviewer B, severity minor)
Location: Slot.lean / Pool.P0233.slot_expect_alg (and AlgOK.lean's κ parameter)
Problem: Two unrelated quantities share the name κ. The binder κ ∈ (0,1] is P0227's variance-adaptive htrue constant (it enters ρOK = Lc/κ + … and vOK through slack), while P0228's κ = (Σ_j sl_j)(Σ_j x_j) is the coefficient of Σ E[bPol − aPol] in the same conclusion. A reader of the statement or the module docs can confuse them, e.g. when checking the absorption condition wE ≥ κ. Rename one (e.g. κc for P0227's) or say this explicitly in the docstrings and description.
Author (round 1): [fixed] Clarified rather than renamed. Renaming would break the named-argument calls into P0227, whose lemmas use κ. AlgOK.lean's module doc has a new paragraph 'Notation: two different κ'. It says that the binder κ (vOK, ρOK, rOK, slot_expect_alg; 0 < κ ≤ 1) is always P0227's htrue constant, and that P0228's coefficient (Σ_j sl_j)(Σ_j x_j) is written out and never named κ. It also says the absorption wE ≥ (Σ_j sl_j)(Σ_j x_j) concerns the latter. ρOK's docstring, Slot.lean's module doc and slot_expect_alg's docstring repeat the distinction.
Reviewer A (round 1): resolved — AlgOK.lean's module doc (line 14) now has 'Notation: two different κ', and Slot.lean's module doc and ρOK's docstring repeat that the binder κ is P0227's constant, while P0228's coefficient (Σ_j sl_j)(Σ_j x_j) is written out. Clarifying rather than renaming is acceptable.
Reviewer B (round 1): resolved — AlgOK.lean's module doc now has 'Notation: two different κ': the binder κ is always P0227's constant, and P0228's coefficient (Σ_j sl_j)(Σ_j x_j) is written out and tied to the absorption condition. ρOK's docstring repeats it. Clarifying instead of renaming is reasonable, since the named-argument calls into P0227 use κ.
Reviewer C (round 1): resolved — AlgOK.lean's module doc now has a 'Notation: two different κ' paragraph (I read it). It states that the binder κ ∈ (0,1] is P0227's htrue constant, and that P0228's coefficient (Σ sl)(Σ x) is written out and never named κ. It also says the downstream absorption concerns the latter.

### Issue B2 (reviewer B, severity minor)
Location: AlgOK.lean / Pool.P0233.ρOK (via P0226's αT)
Problem: ρOK includes αT = (2L+1)(log|Spec| + 2δT)/η, so with a perturbation bound δ > 0 (P0225's self-rounding ρ⋆, needed for the finite-state twin) the interval constant has a term 2(2L+1)δT/η of horizon scale. restD charges ρOK once per rate-jump window (×(2|Wj|+1)) and once per copy budget rOK, so this matters at the √(nT) rate unless δ ≤ O(1/T). The statements are correct; the module doc should note that ρOK is informative only for δ = O(1/T) (or δ = 0, as in the tests).
Author (round 1): [fixed] AlgOK.lean's module doc has a new paragraph 'Scale of ρOK'. ρOK contains αT with the term 2(2L+1)δT/η of horizon scale. restD charges ρOK once per rate-jump window and once per copy budget, so ρOK is informative only for δ = O(1/T) (e.g. δ = 0, or P0225's ρ⋆ with ε ≤ 1/T). ρOK's docstring and the PR's limitations say the same.
Reviewer A (round 1): resolved — The 'Scale of ρOK' paragraph (AlgOK.lean line 20) and ρOK's docstring state that αT's 2(2L+1)δT/η is horizon-scale and that ρOK is informative only for δ = O(1/T). The description already listed this in its limitations at step 2.
Reviewer B (round 1): resolved — The module doc has a 'Scale of ρOK' paragraph and ρOK's docstring says it is informative only for δ = O(1/T), which is what I asked for. The statements were already correct.
Reviewer C (round 1): resolved — The module doc's new 'Scale of ρOK' paragraph says that αT's 2(2L+1)δT/η is horizon-scale and that ρOK is informative only for δ = O(1/T). This matches my own step-1 observation, and the scope is now explicit.

### Issue B3 (reviewer B, severity minor)
Location: Tests.lean
Problem: Test coverage only: the single instance has |ι| = 1 and T = 2, where ρOK exceeds T, so AlgOK holds pathwise for a trivial reason (acknowledged in the docstring), and slot_expect_alg's conclusion is never evaluated. No instance exercises alg_vs_copy with an active copy, or prob_not_algOK in an informative regime ((|ι|+2)(T+1)²e^{−Lc} < 1 with ρOK < T).
Author (round 1): [concede] Agreed, test coverage only. The new limitation bullet 'Test coverage is non-vacuity only' states it. There is no informative-regime instance, slot_expect_alg's conclusion is never evaluated, alg_vs_copy is never used with an active copy, and no test shows that AlgOK with ALG's budgets binds. The added negative control algOK_fails_neg shows only that the event constrains its constant. The statements are unchanged.
Reviewer A (round 1): resolved — A coverage gap that is conceded and disclosed as a limitation. The added negative control helps; no statement is affected.
Reviewer B (round 1): resolved — Conceded as a coverage limitation, now stated up front. The new negative control adds a little. No statement is affected.
Reviewer C (round 1): resolved — Conceded as a coverage gap and disclosed in the limitations. An informative-regime instance is not concretely evaluable. The added negative control and the derived non-vacuity instance are adequate for a lemma whose proof is kernel-checked.

### Issue B4 (reviewer B, severity minor)
Location: PR.md (Slot.lean bullet and Limitations) / Pool.P0233.slot_expect_alg
Problem: The κ clash from step 1 carries into the description. The Limitations' '0 < κ ≤ 1' and ρOK's Lc/κ use P0227's variance constant, while the Slot.lean bullet's 'κ·Σ_u E[bPol − aPol]' and '(X₁+κ)' use P0228's κ = (Σ_j sl_j)(Σ_j x_j). The description never says these are different quantities. A one-line note (or renaming one) is needed so that downstream absorption (wE ≥ P0228's κ) is not confused with P0227's κ ≤ 1.
Author (round 1): [fixed] PR.md now has a 'Two different κ' limitation bullet. The Slot.lean bullet writes P0228's coefficient explicitly as (Σ_j sl_j)(Σ_j x_j)·Σ_u E[bPol − aPol] and (X₁ + (Σ_j sl_j)(Σ_j x_j))·T·(…), marked as not the binder κ. The 'Why' paragraph names it κ_P0228 = (Σ_j sl_j)(Σ_j x_j).
Reviewer A (round 1): resolved — The κ clash is now disambiguated in the Lean docstrings I checked (AlgOK.lean, Slot.lean). The author reports a matching 'Two different κ' bullet in PR.md and an explicit coefficient in the Slot.lean bullet. Documentation only.
Reviewer B (round 1): resolved — The author reports a 'Two different κ' limitation bullet and the explicit coefficient in the Slot.lean bullet. This matches the module-doc paragraph I checked in AlgOK.lean, and the Lean names nothing else κ.
Reviewer C (round 1): resolved — Per the author's itemized answer, PR.md now has a 'Two different κ' limitation bullet and writes P0228's coefficient out explicitly. The matching wording is visible in the Lean docstrings I checked (PR.md is not in my workspace copy).


## Panel 1 (first): final votes
- Reviewer A: accept — The Lean correctly proves P0228's AlgOK for P0212's ALG on P0220/P0227's good events, with the constant ρOK and the path-dependent budget vOK. vOK is bounded pathwise by deterministic bias terms plus (η/2)·VR, so it is a genuine budget and not a loophole. The failure probability (|ι|+2)(T+1)²e^{−Lc} is a correct union bound, and slot_expect_path/slot_expect_alg faithfully generalize P0228's slot_expect. Every issue was minor (test coverage or documentation) and is fixed or disclosed on the current revision: the negative control algOK_fails_neg, the κ disambiguation, and the scale of ρOK. No evidence of a defect stands.
- Reviewer B: accept — The Lean correctly derives P0228's AlgOK for P0212's ALG from P0226's learner inequality, P0220's IX good events and P0227's htrue. The union bound gives P(¬AlgOK) ≤ (|ι|+2)(T+1)²e^{−Lc}, and the statement and proof of P0228's probing bound carry over to path-dependent budgets. All issues were minor documentation or test-coverage points, and all are resolved in the revision; no evidence of a defect was raised.
- Reviewer C: accept — The Lean proves what it says: P0228's AlgOK holds for P0212's ALG on P0220's and P0227's good events, with the path-dependent budget vOK and the constant ρOK; the union-bound failure probability is (|ι|+2)(T+1)²e^{−Lc}; slot_expect is restated faithfully for path-dependent budgets and instantiated. All issues were minor and are resolved: a negative control was added, the two meanings of κ and the horizon-scale part of ρOK are now documented, and the coverage limits are disclosed. No evidence of a defect stands.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands