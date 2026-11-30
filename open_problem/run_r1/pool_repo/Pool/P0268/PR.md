type: lemma
title: P0250's ALG-term bound (run_bound_param, alg_expect_param, alg_expect_final for withAlgG) re-derived through P0249's AGE-RESTRICTED walk, with record margins ΛPc j m = ΛP j (min m (lenOf j)) capped at the thread lifetime: equal to P0250's ΛP at every reachable age, bounded per thread (ΛPc ≤ ΛP j (lenOf j)) and constant beyond lenOf j, and strictly below ΛP at some age; this hΛ' is implied by P0250's; conclusions identical to P0250's (compatibility with the probing remainder's per-thread clock bound is CLAIMED, not proved)
tags: walk, margins, assembly, upper-bound
depends: P0250, P0249, P0242, P0238

**Limitations up front.**
- Re-derivation only. `run_bound_param_age`, `alg_expect_param_age` and `alg_expect_final_age` have P0250's
  hypotheses and conclusions. There are two differences: the margin link `hΛ'` asks the rule margins to dominate the
  CAPPED `ΛPc` (instead of P0250's `ΛP`), and a natural `Θn` bounds every `thr0` (`hΘn`, as in P0249).
- **CLAIMED, not proved here: compatibility with the probing remainder.** No declaration exhibits rule margins `Λ`
  satisfying both this `hΛ'` and P0238's clock bound (`hΛ` with an antitone `Λbar`, `hΛa`) or P0255's `hΛn`.
  The natural per-thread constant `ΛP j (lenOf j)` (from `ΛPc_le`) is NOT antitone in the thread index in general
  (`lenOf 0 = T` can exceed `lenOf 1`), so a running maximum over threads would be needed. P0238 also indexes `Λbar`
  by `curT` at the check round, while `hΛ'` indexes by `curT` at `u + 1`.
- The headline theorems are not instantiated on a concrete instance (nor are P0250's). `hΛ'_of_P0250` shows that every
  instance of P0250's hypotheses (with `hΘn`) is an instance of this PR's.
- No margin family, no parameter choice and no evaluation of the walk weights are given here. `E[nBad_j]` stays open
  (P0259 averages P0207's form; the bridge from P0242's run to P0207's form is still open, as in P0250).

**Why.** P0250 discharges every walk-shape hypothesis of P0242's per-run bound with the family `f(m) = A + B√m`. Its
record margins `ΛP j m` contain P0222's width `Wocc(m)` and the B̂ width at the age `m`, for EVERY age (P0242's
`hΛ`), and its margin link `hΛ'` requires the rule margins `Λ x u ≥ ΛP(curT x (u+1), age)` for every copy and round.
Since `Wocc` is unbounded (P0249's `Wocc_unbounded`), such rule margins are unbounded in the age. Then they cannot
satisfy the per-thread clock bound `Λ x c ≤ Λbar(thread)` that the probing remainder's count bound needs (P0238's
`hΛ`, P0255's `hΛn`). P0249 needs the walk's margin condition only at reachable ages `m ≤ lenOf j`. With the capped
`ΛPc` both requirements can PLAUSIBLY hold at once (CLAIMED, see Limitations). At reachable ages `ΛPc = ΛP` (`ΛPc_eq`). At every age `ΛPc ≤ ΛP j (lenOf j)`
(`ΛPc_le`), a per-thread constant.

**Proved (`Pool/P0268/AlgAge.lean`).**
- `Pool.P0268.ΛPc` (definition above). `Pool.P0268.ΛPc_eq` (`m ≤ lenOf j ⇒ ΛPc j m = ΛP j m`).
  **`Pool.P0268.ΛPc_le`** (`ΛPc j m ≤ ΛP j (lenOf j)`, for `cB, Lb, Ls, M ≥ 0`; by monotonicity of P0158's `widV` and
  P0222's `Wocc_mono`).
- **`Pool.P0268.ΛPc_le_ΛP`**: `ΛPc j m ≤ ΛP j m` at every age. **`Pool.P0268.hΛ'_of_P0250`**: P0250's margin link
  (`ΛP ≤ Λ`) implies this PR's (`ΛPc ≤ Λ`), so this PR's theorems apply wherever P0250's do (given `hΘn`).
- **`Pool.P0268.run_bound_param_age`**: P0250's `run_bound_param` with P0249's `run_bound_occG_age` in place of
  P0242's `run_bound_occ`. The restricted margin condition is discharged by `ΛPc`'s definition (`min_eq_left`).
- **`Pool.P0268.alg_expect_param_age`**, **`Pool.P0268.alg_expect_final_age`**: P0250's `alg_expect_param` and
  `alg_expect_final` through `run_bound_param_age` (same right-hand sides).

**Tests (`Pool/P0268/Tests.lean`).**
- `ΛPc_const`: beyond the lifetime (`m ≥ lenOf j`) the capped margin is constant, `ΛPc j m = ΛPc j (lenOf j)`.
- **`ΛPc_lt_ΛP`**: when P0222's width grows (`Ls, M > 0`), there is an age `m` with `ΛPc j m < ΛP j m` STRICTLY
  (via P0249's `Wocc_unbounded`). So this PR's `hΛ'` is strictly weaker than P0250's, not a relabelling.
