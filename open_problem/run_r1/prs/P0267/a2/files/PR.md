type: lemma
title: P0250's expected walk weight E[walkW(nBad)] from the expected TOTAL bad count Kb = E[Σ_{k<D} nBad_k]: ≤ D·max(ρ,1)·(A·Kb + B·(√(T·Kb) + √(Bt 0))) (exp_walkW_nbad), via the pathwise per-thread cap nBad_j ≤ T/Bt_j + 1; bounding Kb itself (P0185/P0197 count for P0250's run) is NOT done
tags: assembly, walk, counting, upper-bound
depends: P0250, P0259, P0135, P0065, P0228

**What is proved.**

1. `Pool.P0267.nBadB_le` and `Pool.P0267.nBadB_le_real`: P0135's `nBadB T B t j ≤ T / B j + 1`, for any outcome
   function `t`. Bad epoch starts of thread `j` are multiples of `B j` below `T`; the proof uses P0259's
   `card_dvd_range_le`. This is the same fact as P0259's `nBadB_mul_le`, written as a count.
2. `Pool.P0267.sqrt_mul_min_le`: `√b·x ≤ √(T·K) + √b` whenever `0 ≤ x ≤ min(T/b + 1, K)` and `b > 0`.
3. `Pool.P0267.walkW_le_count`: for P0250's per-thread walk weight
   `walkW A B Bt D ρ nb = Σ_{1≤j<D} ρ(A + B√Bt_j)·nb(j−1) + (A + B√Bt_{D−1})·nb(D−1)` the bound
   `walkW ≤ D·max(ρ,1)·(A·K + B·(√(T·K) + √(Bt 0)))` holds under these hypotheses:
   - every count satisfies `0 ≤ nb j ≤ T/Bt j + 1` and `nb j ≤ K`;
   - `D ≥ 1` and epochs are positive;
   - epochs are nonincreasing on threads `< D`.
4. `Pool.P0267.walkW_expect`: `walkW` is linear in the counts, `E[walkW(nb)] = walkW(E[nb])`.
5. `Pool.P0267.exp_walkW_le`: for weights `w ≥ 0` with `Σ w = 1` and pathwise counts `0 ≤ nb ω j ≤ T/Bt j + 1`,
   `E[walkW(nb)] ≤ D·max(ρ,1)·(A·Kb + B·(√(T·Kb) + √(Bt 0)))` with `Kb = E[Σ_{k<D} nb_k]`. The step is that each
   `E[nb_j] ≤ min(T/Bt j + 1, Kb)`.
6. `Pool.P0267.exp_walkW_nbad`: item 5 instantiated with exactly the `E[walkW(nBad)]` term of P0250's
   `alg_expect_final`. That is, P0250's `nbad` for `P0225.withAlgG`, the weights `pw (wR QQ)` over `T` round coins,
   and P0065's `BtHyp` for the epochs. Here `Kb` is the expectation over the `T` round coins for FIXED sampling/filter
   arrays (`ωs`, `φ`) and `rc0`, exactly like P0250's term.

**Why it matters.** P0250 left `E[walkW(nBad)]` open and noted that `√(nT)` needs per-thread bounds
`E[nBad_j] ≲ min(n·polylog, T/Bt_j)`. This PR shows that the per-thread form is not needed. The pathwise cap
`T/Bt_j + 1` plus the expected TOTAL count `Kb` already give `D·max(ρ,1)·B·√(T·Kb)` plus lower-order terms.
Informally (CLAIMED, not proved here): with `Kb ≲ n·polylog`, as P0185's closed count suggests for the matching
process, this term is `Õ(B·√(nT))`, the target rate when `B = polylog`.

**Limitations.**
- The bound is per array. P0185/P0197/P0207's counts average over the sampling/filter arrays. To use them, a
  consumer averages this bound over the arrays (weights summing to 1). The `√(T·Kb)` term then needs Jensen
  (concavity of `√`: `E_arr √(T·Kb) ≤ √(T·E_arr Kb)`), which is not proved here. Do not plug an array-averaged count
  into the per-array statement directly.
- `Kb` is not bounded here. One needs a bridge from P0250's `nbad` (P0242's run of `withAlgG`) to P0185/P0197's bad
  opportunity count, as P0259 does for P0207's form.
- The factor `D` (number of threads, `≈ log T`) is crude; no geometric summation is attempted.
- `A, B, ρ` are P0250's `AP`, `BP` and `ρ`, and their size is not evaluated.

**Tests** (`Pool/P0267/Tests.lean`):
- Exact count `nBadB = 4` for "every round bad", `T = 8`, epoch `2`, with the cap `≤ 8/2 + 1`.
- Negative control `plus_one_needed`: without `+ 1` the cap fails (`T = 7`).
- `walkW_le_count` applied to P0250's test weight on `bt4`.
- Negative controls for the count hypotheses:
  - `cap_needed` violates both caps.
  - `K_cap_needed` violates only `nb ≤ K`.
  - `T_cap_needed` violates only `nb ≤ T/Bt + 1`.
  Each breaks the bound.
- `exp_walkW_le` with two-point weights `(1/2, 1/2)`.
- `exp_walkW_nbad` instantiated on P0231's `withAlgG` test instance (P0194's `par`), with `IsLaw`, `N > 0` and
  `BtHyp` discharged, so its hypotheses are jointly satisfiable.
