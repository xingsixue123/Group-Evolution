type: lemma
title: F5 glue for P0256's split probing remainder restDsplit with the learner's budgets: with window-form copy budgets r x t = ρ₁ + Σ_{[E x,t)} v (P0243's rOK) and fits, restDsplit(v, r) ≤ restDsplit(0, r ≡ ρ₁) + 2S'·(Σ_j x_j)·Σ_{[0,T)} v (jump windows into a coarse thread overlap ≤ S' times, P0247's sum_win_le), so E_T[[G]·restDsplit] ≤ E_T[[G]·(budget-free restDsplit)] + 2S'(Σ_j x_j)·E_T[[G]·Σ v] (bounding E_T[[G]·Σ v] for v = vOK via P0243's budget_sum is NOT composed here)
tags: probing, assembly, credit, upper-bound
depends: P0256, P0247, P0243, P0263, P0223, P0154

**Limitations first.**
- **Only the budgets are separated.** The budget-free remainder `restDsplit(0, r ≡ ρ₁)` is not bounded here. P0256's
  `restDsplit_le_count` bounds its fine-thread part by counts on fitting paths. Its capped end term and coarse
  `ρ₀`-terms are P0239/P0256's. With P0243's `rOK`, `ρ₁ = ρOK`.
- The constant `2` loses a factor of up to 2 on the fine threads' share: there the variance budget enters once,
  through P0256's coefficient shift.
- Fixed sampling/filter bits; `G` must imply that every thread fits before `T`.

**Why.** P0262's endgame uses P0256's split remainder (F1/F5, at machine level P0263's `regret_le_absorbedS`) with the
learner's budgets in expectation. The budgets enter `restDsplit` in three places:
- `S'·V[0,T)` per coarse thread;
- the copy budgets `Σ_{Wj} r⁺` per coarse thread;
- `S'·(Σ_fine x)·V[0,T)` in the coefficient shift.

With a constant bound `Rb` on `r`, as in P0238, each jump would be charged the whole horizon budget. That is linear
in `T` times the jump count (P0247's Why). With the window form, P0247's multiplicity bound makes all of them linear in
`V[0,T)` with coefficient `≤ 2S'·Σ_j x_j`. That coefficient is `≤ 2wE` under P0234's absorption condition.

**Proved (`Pool/P0280/Split.lean`).**
- **`restDsplit_le_win`** (pathwise, fits before `T`, `x ≥ 0`, `v ≥ 0`, `ρ₁ ≥ 0`, any `fine`):
  `restDsplit(v, ρ₀, c, r_win) ≤ restDsplit(0, ρ₀, c, r ≡ ρ₁) + 2·S'·(Σ_j x_j)·Σ_{[0,T)} v`.
- **`good_restDsplit_win`** (expectation, `v` a function of the coin path, any `G` implying fits):
  `E_T[[G]·restDsplit(v, r_win)] ≤ E_T[[G]·restDsplit(0, r ≡ ρ₁)] + 2S'·(Σ_j x_j)·E_T[[G]·Σ_{[0,T)} v]`.
  **Not composed here:** for P0243's `vOK`, the last expectation should be `≤ T·Cb(S')`. This would come from P0243's
  `budget_sum`, which is stated for `G` = "every thread fits before `T`" and under its own hypotheses (`withAlgG`
  instance with `IsLaw`, `0 ≤ η`, `P.wE = wE > 0`, `γ > 0`, `1 ≤ G`, `κ ≥ 0`, `T ≤ 2^L`). A general `G ⊆ fits` would
  also need `vOK ≥ 0` and monotonicity in `G`, as in P0254's `algTerm_alg_le`. No declaration of this PR states this
  bound; the composition is left to the assembly.

**Tests (`Pool/P0280/Tests.lean`).** Instantiation checks only. They show joint satisfiability, not that the bound
or its constant is tight.
- An `example` of `restDsplit_le_win` on P0223's two-thread instance `par2` (every run fits), with thread `1` fine and
  `v ≡ 1`. `restDsplit_le_win` has no law hypothesis.
- `Pool.P0280.Tests.par2_not_law`: `par2` itself is NOT a law (its weights sum to 7/8). So the expectation theorem is
  tested on the lawful variant `Pool.P0280.Tests.par2L` (`par2` with `wE := 3/8`), and `Pool.P0280.Tests.par2L_law`
  proves `IsLaw` for it.
- An `example` of `good_restDsplit_win` on `par2L` with every hypothesis discharged, including `IsLaw`. It uses a
  genuinely path-dependent `v` and `G` = every thread fits.

🤖 Generated with [Claude Code](https://claude.com/claude-code)
