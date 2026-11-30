# P0248: lemma — ALG's copy slacks rOK = R0 + V[E x, t) in P0228's restD cost 2κ·V[0,T) in total, not Σ_j x_j|Wj|·V[0,T) (window multiplicity): pathwise split, expectation form, and P0233's good term split

Status: withdrawn; review panels: 1; revisions: 1

## Description (PR.md)
type: lemma
title: ALG's copy slacks rOK = R0 + V[E x, t) in P0228's restD cost 2κ·V[0,T) in total, not Σ_j x_j|Wj|·V[0,T) (window multiplicity): pathwise split, expectation form, and P0233's good term split
tags: probing, design-z, upper-bound, assembly
depends: P0228, P0223, P0154, P0233

**What.** P0233 (`rOK`) gives P0223's copy hypothesis `hA` with path-dependent slacks `r x t = ρOK + Σ_{[E x, t)} vOK`.
P0228's `restD` charges `Σ_j x_j·Σ_{(x,t) ∈ Wj} max 0 (r x t)` over P0223's jump pairs. Bounding `r` uniformly (as
P0238's `restD_le` does with `Rb`) needs `Rb ≥ V[0,T)` and costs `Σ_j x_j·|Wj|·V[0,T)`. With `|Wj| ≤ S'·C_j` and
P0150's rates `x_j·C_j ≈ n`, that is about `n·V[0,T)`, which is roughly `n√T` for ALG's variance budget. This PR
uses instead the multiplicity of the jump windows (P0223's `mult_le`: at most `S' = Σ_j sl_j` per thread on fitting
rounds).

**Proved (all pathwise statements need only that every thread fits before `T`).**
- `Pool.P0248.sum_Wj_le`: for `R0 ≥ 0` and `v ≥ 0`, `Σ_{(x,t) ∈ Wj} max 0 (R0 + V[E x, t)) ≤ |Wj|·R0 + S'·V[0,T)`.
  Proof: P0154's `sum_windows_eq` and P0223's `mult_le`.
- `Pool.P0248.restD_eq`: `restD(v, r) = restD(v, 0) + Σ_j x_j·Σ_{Wj} max 0 r`.
- `Pool.P0248.restD_eq_v`: `restD(v, r) = restD(0, r) + (Σ_j x_j)·S'·V[0,T)`.
- `Pool.P0248.restD_split`: `restD(v, R0 + V-window) ≤ restD(0, 0) + Σ_j x_j·|Wj|·R0 + 2κ·V[0,T)`, with
  `κ = S'·Σ_j x_j` (P0228's multiplier).
- `Pool.P0248.good_split`: the same split in expectation over `T` round coins, for path-dependent budgets `v ω`, for
  any event `G` implying fits: `E[[G]·restD(v, R0 + V-window)] ≤ E[[G]·(restD(0, 0) + Σ_j x_j|Wj|R0)] +
  2κ·E[V[0,T)]`.
- `Pool.P0248.good_alg`: the instance for P0233's `slot_expect_alg`. Its good-event term
  `E[[G]·restD(vOK, ρOK, 0, rOK)]` is at most `E[[G]·(restD(0, ρOK, 0, 0) + Σ_j x_j|Wj|ρOK)] + 2κ·E[Σ_{u<T} vOK_u]`.
  Here `rOK` is definitionally `ρOK + vOK-window`.

**Consequence for the budget (CLAIMED arithmetic, not proved here).** After this split, ALG's slacks enter the
probing term as (a) `Σ_j x_j|Wj|·ρOK ≤ S'·Σ_j x_j C_j·ρOK`, which is `≈ S'·D·n·ρOK` and requires
`ρOK ≲ √(T/n)·polylog` (so η ≳ √(n/T) in αT), and (b) `2κ·E[Σ vOK]`, which is polylog·E[ΣVR]-type.
`E[Σ_{u<T} vOK_u]` is NOT bounded here; no lemma in the pool bounds `E[VR]` yet.

**Not done / limitations.**
- `restD(0, ρOK, 0, 0)` is bounded by counts via P0238's `restD_le` (with `v = 0`, `Rb = 0`). P0239 (in review,
  other author) observes that P0228's end-rate term is linear in `T` for P0194's finest thread. So the end-rate part
  should be taken from P0239's capped `restDcap` once that is merged. `sum_Wj_le` applies there unchanged, since it is
  about P0223's `Wj` only. The `restD_*` decompositions are for P0228's `restD` and would need restating for `restDcap`.
- Nothing about `algT`, P(¬Fit), or parameters.

**Tests (`Pool.P0248.Tests`).**
- Hypotheses discharged: `sum_Wj_le` and `restD_split` on P0223's two-thread `par2` (P0238's `fits_par2`), and
  `good_alg` on P0233's consumer instance `parΛ` with P0212's ALG.
- `restD_v_par2` computes the `v`-part exactly: `restD(v ≡ 1) = restD(v ≡ 0) + 9/4` at `T = 3`, from
  `(1/4 + 1/8)·2·3`.
- Negative control `window_charged`: one pair with window `[0,2)` and `v ≡ 1` costs `2 > R0 = 0`. The window budget
  is really charged, and only its multiplicity form is cheap.


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: Tests.lean / Pool.P0248.Tests.window_charged
Problem: Labelled a 'negative control', but it only evaluates max 0 (0 + isum (fun _ => 1) 0 2) = 2; it does not show that any PR statement fails without a hypothesis (e.g. that sum_Wj_le fails without hfit/the multiplicity bound, or that the |Wj|·V[0,T) bound would be worse on some run). It documents nothing about the PR's declarations. Coverage/wording only, not a defect of the statements.

### Issue B1 (reviewer B, severity minor)
Location: Tests.lean / Pool.P0248.Tests.window_charged
Problem: Labelled a 'negative control', but it only evaluates max 0 (0 + V[0,2)) = 2 for a constant sequence; it does not involve Wj, multiplicity or any PR theorem, so it does not show that any hypothesis of sum_Wj_le (LayOK, fits, R0 ≥ 0, v ≥ 0) is needed or that the naive bound would be worse. Either rephrase as an illustration or give a genuine negative control (e.g. dropping hfit/hv breaks sum_Wj_le).

### Issue B2 (reviewer B, severity minor)
Location: Window.lean / restD_split, good_split, Alg.lean / good_alg (scope)
Problem: Only the V-part of the window slacks is reduced to multiplicity; the constant part is still charged per jump as Σ_j x_j·|Wj|·R0 (R0 = ρOK, which contains Lc/κ + αT + Lc/(2wEγ)). Whether this term is small depends on counting |Wj| (jumps ≈ S'·#restarts per thread), which is not done here. Fine as stated in Lean; the description should not present the good term as fully bounded.


## Decision: withdrawn — withdrawn by the author