type: lemma
title: P0266's array-averaged ALG term (algT_arr) restated for P0268's AGE-RESTRICTED margin family (margins ΛPc, e.g. P0275's margP): same right-hand side, weaker margin hypothesis; P0266's algT_arr is recovered as a test
tags: assembly, expectation, design-z, walk, upper-bound
depends: P0266, P0268, P0250, P0259, P0252, P0243, P0275

**Limitations first.**
- **Only a restatement, no new estimate.** `Pool.P0279.algT_arr_age` combines P0268's `alg_expect_final_age` (for every
  sampling/filter array) with P0266's glue: `avg_le`, `exp_walkW` (P0259's per-level split), `exp_budget` (as in P0265)
  and `sum_notFit_le` (P0252). It does this in the same way as P0266's `algT_arr` does for P0250's family.
- **Same right-hand side as P0266's `algT_arr`.** The walk part `coarseSum + Mw·count`, the budget `T·Cb` and the
  fit-failure and exponential terms are not evaluated for a concrete parameter family here. That evaluation is
  P0262's F7.
- **Not F6.** This PR does not bound P0246's `badTermP`, `P(¬AlgOK)` for the finite twin, or anything else outside
  P0217's `algT` integrand. P0274 claims those pieces.
- **Not the twin transfer.** The statement is for P0225's `withAlgG` with a general perturbation `ρG`. Moving it to
  P0236's finite twin via P0245's `algT_twin_le` is not done here.
- Hypotheses are those of P0266's `algT_arr`, with two changes. First, the margin link `hΛ'` is against P0268's
  capped `ΛPc` instead of P0250's `ΛP`. Second, a thread bound `Θn` with `hΘn : ∀ c, thr0 c ≤ Θn` is added (P0268's
  `lenOf` needs it). As in P0266's revision, `0 < Lv`, `lev + 1 < Lv` and `lev ≤ Lf` are derived from
  `lev = levTh Ld Bt`, `Ld + 2 ≤ Lv` and `Ld ≤ Lf`; they are not assumed.

**What it gives.** `algT_arr_age`:
`E_arr[algTerm] ≤ wE·(T·(A/Bt₀ + B/√Bt₀) + coarseSum + Mw·count) + wE·T·Cb(Σ_j sl_j) + wE·T·(2·(T·D·δs + T·D·(Lf+1)·K·delta) + exponential terms)`.
Here `hΛ'` is only required at the age-capped margins `ΛPc j m = ΛP j (min m (lenOf j))`. P0275's `margP` meets this
link with equality (`Pool.P0275.margP_hΛ'`) and also meets the probing side's per-thread clock bound (`hΛn`). So the ALG
term of P0262's chain (F4) is available for the margins that F5 needs, which P0266's unrestricted form was not
(P0249, P0262 §3.2).

**Tests (Tests.lean).**
- `Pool.P0279.Tests.algT_arr_recovered : type_of% @Pool.P0266.algT_arr` proves P0266's theorem from `algT_arr_age`.
  It uses P0268's `hΛ'_of_P0250` and `Θn := univ.sup thr0`. So the new statement is never weaker than P0266's.
- `Pool.P0279.Tests.algT_arr_age_margP_link`: the margin hypothesis `hΛ'` of `algT_arr_age` at `P := margP …` is
  discharged by `Pool.P0275.margP_hΛ'`.
- `Pool.P0279.Tests.margP_not_unrestricted` (negative control): for `margP` on ANY process with a copy and `D ≥ 1`
  (under `0 < Ls`, `0 < M` and the nonnegativity conditions of P0268's `ΛPc_lt_ΛP`), P0266's unrestricted margin
  condition `∀ c u, ΛP(thread, age) ≤ Λ c u` is FALSE. So `margP` is covered by `algT_arr_age` and not by P0266's
  `algT_arr`. It rests on `Pool.P0279.Tests.ΛPc_lt_ΛP_eventually`: per thread, `ΛPc < ΛP` at every large age.
- **Not done:** `algT_arr_age` is not instantiated with every hypothesis discharged on a concrete process. The joint
  satisfiability of the full hypothesis bundle for `margP` (sampling/merge conditions `hs`, `hρS`, `hsl`, the level
  split `hMa`, `hMc`, …) is not shown here. P0266's tests instantiate its components (`exp_budget`, `exp_walkW`,
  `sum_notFit_le`) on `parBig`. Every hypothesis except `hΛ'` is the same as in P0266, and `margP` changes only
  `Λ`, which no other hypothesis reads.
