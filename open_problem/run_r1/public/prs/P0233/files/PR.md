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
