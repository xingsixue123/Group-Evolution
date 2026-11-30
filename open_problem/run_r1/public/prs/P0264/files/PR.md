type: lemma
title: P0207's expected walk right-hand side LEVEL BY LEVEL: each level's bad count is bounded both by the expected total bad count Kb (P0185) and by its number of epoch starts NE/Bt j + 1 (nBadB_le_mult), so E[NE·a₀ + Σ_j Bt(j−1)·nBad_{j−1}·a_j + nBad_{D−1}·c] ≤ NE·a₀ + Σ_j Bt(j−1)·a_j·min(Kb, NE/Bt(j−1) + 1) + c·min(Kb, NE/Bt(D−1) + 1) (exp_walkRHS_lvl); P0207's single weight M·Kb charges the coarse levels' weights √(Bt·Kc) to all ≈ n·polylog bad points
tags: walk, expectation, assembly, upper-bound
depends: P0207, P0135, P0200, P0197, P0185

**Limitations up front.**
- Generic in P0207's setting (`exp_walkRHS_X`'s hypotheses, including its count hypothesis `hcount` with bound `Kb`),
  plus `0 < Bt j`, `a ≥ 0`, `c ≥ 0`. It does NOT bridge P0242/P0250's run (`rhD`, `lay`, `zc`, `lev`) to P0207's
  form (entry-order layout, `levTh`, `rhXR`, `zE`). That bridge is still open (P0250's limitation).
- The rate claim below (that this makes the walk's bad part `Õ(√(nT/q))` for P0244/P0261's parameters) is CLAIMED
  arithmetic, not proved here.

**Why.** P0250 evaluates P0242's walk bound with the family `f(m) = A + B√m`. A bad start of thread `j − 1` costs
`Bt(j−1)·a_j ≤ ρ(A + B√Bt_j)`, so the coarse levels' weights are about `B√T`. P0207's `exp_walkRHS_X` charges ONE
weight `M ≥ max_j Bt(j−1)·a_j` to the total expected bad count `Kb ≈ n·polylog` (P0185). With `M ≈ B√T` that is
`≈ n·B√T`, which is `√n` too much for `√(nT)`. P0250 names the natural input `E[nBad_j] ≲ min(n·polylog, T/Bt_j)`
as open, together with the pathwise bound `nBad_j ≤ T/Bt_j`. CLAIMED: with both bounds, level `j` costs
`≲ B·min(n√Bt_j, T/√Bt_j) ≤ B√(nT)`, so all levels together cost `≤ ρ·B·D·√(nT)`.

**Proved (`Pool/P0264/WalkLvl.lean`).**
- `Pool.P0264.card_mult_le`: at most `NE/B + 1` multiples of `B > 0` below `NE`.
- `Pool.P0264.nBadB_le_mult`: P0135's `nBadB NE B t j ≤ NE/B j + 1` (pathwise, every outcome function).
- **`Pool.P0264.exp_walkRHS_lvl`**: the statement in the title. Each level's count is `≤` the total count CNT
  pathwise. This is P0207's `nBadB_le`/`sum_card_filter_eq` step, applied to a single level. It is also `≤ NE/Bt + 1`
  pathwise. Taking expectations, `E[nBad_j] ≤ min(E[CNT], NE/Bt j + 1) ≤ min(Kb, NE/Bt j + 1)`, and the expectation is
  linear in the levels.

**Tests (`Pool/P0264/Tests.lean`).** `card_mult_example` (multiples of 4 below 10: `3 ≤ 10/4 + 1`, tight by
`decide`), and an arithmetic example of the per-level saving (`min(100, 64/64 + 1) = 2`).
