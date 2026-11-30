type: lemma
title: ALG's term of P0217/P0234 for P0225's withAlgG AVERAGED OVER THE SAMPLING/FILTER ARRAY (P0250's bound for every array → E_arr): horizon congruence of P0186's walk outcomes, P0250's bad counts nbad = P0259's prefix counts nbR (entry-order layout, schedule levTh Ld), E_arr E[walkW] ≤ coarseSum + Mw·count (P0259's split), E_arr P(¬FitA) + P(¬FitF) ≤ 2·(T·D·δs + T·D·(Lf+1)·K·delta) (P0252), E[[G]·ΣV] ≤ T·Cb (P0243), assembled in algT_arr; for P0250's family with UNRESTRICTED-age margins (not yet P0249's age-restricted form)
tags: assembly, expectation, design-z, walk, upper-bound
depends: P0250, P0259, P0252, P0243, P0207, P0186, P0168, P0156, P0176, P0185, P0218, P0210, P0091, P0048

**Limitations first.**
- **The final theorem `algT_arr` is for P0250's family as merged.** Its margin hypothesis `hΛ'` asks the process
  margins to dominate `ΛP` at EVERY age. P0249 (merged) and P0262's endgame note explain why this conflicts with the
  clock-bounded margins that the probing side (P0238/P0256) needs. The age-restricted version (P0249's
  `run_bound_occG_age`, margins `ΛP(j, min(m, lenOf j))`) is NOT done here; I intend to submit it next, on top of this
  PR's glue. Everything else in this PR (`Congr.lean`, `exp_walkW`, `sum_notFit_le`, `exp_budget`, `avg_le`) is
  independent of the margin form.
- **Overlaps (disclosed).** `exp_budget` proves the same as P0265's `budget_goodAll` (P0265 was merged while this PR
  was in review; `exp_budget` is kept because `algT_arr` uses it, written before P0265 was in the pool). P0252's `prob_not_fitsAll` and P0257 bound the fit events for P0217's machine form (`Arr (pp m)`,
  `sh ℓ`). `sum_notFit_le` restates that bound for P0250's `FitA`/`FitF` on `withAlgG` with P0259's array type, using
  P0252's pathwise `fits_actual`/`fits_forced`. P0267 (under review) bounds `E[walkW]` through a TOTAL bad count
  `Kb`; here `E_arr E[walkW]` goes through P0259's per-level split and P0207's count, via the new bridge
  `nbad_eq_nbR`.
- Hypotheses: entry-order layout (`hlay`), schedule `lev = levTh Ld` (`hlevT`, with `Ld + 2 ≤ Lv`, `Ld ≤ Lf`), and
  P0207/P0185/P0259's merge/sampling conditions at horizon `T` with array level `Lf`. **Slot capacity (inherited from
  P0185/P0251/P0252, named explicitly):** `hsl` requires EVERY thread block to hold P0109's bound on ALL members,
  `sl j ≥ D·((s0 + D·Lv·S') + (Lv−1)·S') + D·s0 + 1` for every `j`, i.e. total slots ≈ D × the member bound, with no
  per-thread saving; every design applying `algT_arr` must meet it. P0250's hypotheses are unchanged, including αT's
  horizon term `2δT(2L+1)/η` (for P0225's ρ⋆, δ = ε must be ≈ η/T) and **P0186's `hT : Bt 0 ∣ T`**. With `T ≥ 1` this
  forces `Bt 0 ≤ T`, so `algT_arr` does NOT apply to P0244's merged family `parC`, whose `Bt 0 = 2^(⌊log₂T⌋+1) > T`
  (`Pool.P0244.T_lt_Bt0`); a consumer needs a family with `Bt 0 ∣ T` (e.g. P0261's revision applied at a power-of-two
  horizon, as P0262 proposes). The fine-level weight bound `Mw` and the coarse set `cz` are parameters (P0259).
  Whether `T(A/Bt₀ + B/√Bt₀) + coarseSum + Mw·count + T·Cb` is √(nT)·polylog for a concrete family is NOT evaluated
  here (P0262's F7).
- **New hypotheses relative to P0250's `alg_expect_final`:** `hlevT` with `hLv2`, `hLdf` (schedule), the
  merge/sampling block (`ps`, `q`, `hEm`, `hBm`, `hTθ`, `M0`, `kk`, `hM0`, `hk`, `hp`, `s0`, `δs`, `hs`, `S'`, `hM0S`,
  `hρS`, `hsl`), `hG1`, and the split `Mw`, `hMw`, `cz`, `hMa`, `hMc`. P0250's `hLv`, `hlev` and the array bound
  `hlevLt` are no longer hypotheses: `algT_arr` derives them from `hlevT`, `hLv2`, `hLdf` (as P0185's
  `count_bad_DZ_closed` does).
- **`algT_arr` itself is not instantiated** (as P0250's `alg_expect_final` is not): joint satisfiability of its
  full hypothesis list (P0250's margins `hΛ'`, `h1`, rates `hx0`/`hx`/`hρ` together with the conditions above) is NOT
  exhibited. Its three new ingredients `exp_walkW`, `sum_notFit_le` and `exp_budget` ARE instantiated on one
  instance with every hypothesis discharged (Tests, below); non-vacuity of P0250's own hypotheses is P0250's.

**Why.** P0250 bounds `algTerm` for every FIXED sampling/filter array, with `E[walkW(nbad)]`, `E[[G]·ΣV]` and
`P(¬FitA)`, `P(¬FitF)` left as terms. P0217/P0234's machine bound takes `E_arr` of `algT`. P0207/P0259's expected
bad counts are stated for P0207's PREFIX runs (rule `rhXR` of the coin prefix, slot coins `zE`, layout `sortLay`,
schedule `levTh`), while P0250's `nbad` reads P0194's runs on the extended path (`rhD`, `zc`). The two runs differ
after the horizon, so a congruence is needed: P0186's outcomes up to `T` read the updates only before `T`.

**Proved.**
`Pool/P0266/Congr.lean`:
- `gRun_congr_upd`: P0156's `gRun` up to `T` depends on the update only before `T`.
- `find_congr`, `aRet_congr`, `aRem_congr`, `retT_congr`, `remT_congr`, **`outMix_congr`** (P0186's mixed outcomes
  with horizon `T` agree for updates (actual and forced) that agree before `T`).
- `dzUpd_congr`, `rh_z_agree` (on `extR rc0 yy`, P0194's `rhD`/`zc` equal P0207's `rhXR`/`zE` before `T`).
- **`nbad_eq_round`**, **`nbad_eq_nbR`**: P0250's `nbad` (on the array's bits) equals P0259's `nbR` (cast to ℝ).

`Pool/P0266/Arr.lean`:
- `avg_le` (averaging a per-array bound), `aW` (weights `a₀ = 0`, `a_j = ρ(A + B√Bt_j)/Bt(j−1)`), `aW_nonneg`,
  **`walkW_eq`**: P0250's `walkW = ` P0259's `walkRHS NE D Bt nb aW ccP`.
- `fitA_of_goodR`, `fitF_of_goodR` (P0250's `FitA`/`FitF` from P0252's `GoodR`), **`sum_notFit_le`**:
  `E_arr E[[¬FitA] + [¬FitF]] ≤ 2·(T·D·δs + T·D·(Lf+1)·K·delta)` (P0185's `prob_notGoodAD_le` per round-coin prefix).
- **`exp_budget`**: `E[[GoodAll]·Σ_{u<T}((η/2)VR + slT)] ≤ T·Cb(Σ_j sl_j)` (P0243's `budget_sum`; `slT = vOK`'s
  slack part before `T`).
- **`exp_walkW`**: `E_arr E[walkW(A, B, ρ, nbad)] ≤ coarseSum(aW) + Mw·count` (P0259's `exp_walkRHS_split`), when
  `ρ(A + B√Bt_j) ≤ Mw` at the fine levels and `ccP ≤ Mw`.
- **`algT_arr`**: under P0250's `alg_expect_final` hypotheses (except `hLv`, `hlev`, now derived from the schedule) plus
  the above,
  `E_arr[algTerm] ≤ wE·(T·(A/Bt₀ + B/√Bt₀) + (coarseSum + Mw·count)) + wE·(T·Cb) + wE·T·(2·(T·D·δs + T·D·(Lf+1)·K·delta)
  + 4|ι|(T+1)²e^{−Ls} + 2(T+1)²e^{−Lb} + (|ι|+1)(T+1)²e^{−Lc} + (T+1)²e^{−Lt})`.

**Tests (`Pool/P0266/Tests.lean`).**
- `walkW_eq` instantiated (two threads, `walkW = 16`, `walkW_value`). Negative control `walkW_eq_fails_zero`: with a
  zero epoch length the identity fails, so `0 < Bt j` is needed.
- `avg_le` instantiated on two arrays; `find_congr` on equal predicates; `aW` values at levels 0 and 1.
- **Joint satisfiability of `exp_walkW`, `sum_notFit_le`, `exp_budget`** (`exp_walkW_inst`, `sum_notFit_le_inst`,
  `exp_budget_inst`): each is applied with every hypothesis discharged on P0225's `withAlgG` of P0207's instance
  `parBig` (`T = 2`, `D = 1`, `Lv = 2`, `Ld = Lf = 0`, `ps = 1`, `q = 0`, `S' = 16`, `sl = 53`; `A = 1`, `B = 0`,
  `ρ = M = 1`, no coarse level). The statements conclude `True` and contain the application as a `have` (a term-mode
  `example` exceeds the recursion depth when elaborating the inferred type). It is a small instance (one thread,
  `T = 2`), not a design that meets P0262's rates.
