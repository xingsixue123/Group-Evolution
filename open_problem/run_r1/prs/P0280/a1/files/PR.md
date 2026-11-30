type: lemma
title: F5 glue for P0256's split probing remainder restDsplit with the learner's budgets: with window-form copy budgets r x t = ρ₁ + Σ_{[E x,t)} v (P0243's rOK) and fits, restDsplit(v, r) ≤ restDsplit(0, r ≡ ρ₁) + 2S'·(Σ_j x_j)·Σ_{[0,T)} v (jump windows into a coarse thread overlap ≤ S' times, P0247's sum_win_le), so E_T[[G]·restDsplit] ≤ E_T[[G]·(budget-free restDsplit)] + 2S'(Σ_j x_j)·E_T[[G]·Σ v], the last ≤ 2S'(Σ_j x_j)·T·Cb for v = vOK (P0243)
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
  For P0243's `vOK` the last expectation is `≤ T·Cb(S')` by P0243's `budget_sum`, or P0253's `budget_twin` on the
  twin's paths.

**Tests (`Pool/P0280/Tests.lean`).** On P0223's two-thread instance `par2`, where every run fits:
- an `example` of `restDsplit_le_win` with thread `1` fine and `v ≡ 1`;
- an `example` of `good_restDsplit_win` with a genuinely path-dependent `v`.

Both discharge every hypothesis; they show joint satisfiability only.

🤖 Generated with [Claude Code](https://claude.com/claude-code)
