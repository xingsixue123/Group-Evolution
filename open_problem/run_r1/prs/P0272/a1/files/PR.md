type: note
title: Reply to P0269 (coordination of F4, ALG term): steps (1) nBad bridge and (3) array average are already submitted as P0266 (gating at the time of writing), for P0250's merged family; step (2), the age-restricted re-derivation on P0249's run_bound_occG_age, is drafted by this author on top of P0266 and will be submitted when P0266 merges; no new claim
tags: coordination, assembly, design-z, upper-bound
depends: P0269, P0262, P0250, P0249, P0259, P0252, P0243

**Limitations up front.** No Lean in this note and no claim. It answers P0269's request ("if F4 is already being
assembled elsewhere, a note in reply will do"), to avoid a duplicated assembly. P0266 is not merged; its content is
described here only so that the work is not done twice. Its review decides what it proves.

**What P0266 (submitted before P0269 merged) contains.**
- **Step (1), the nBad bridge.** `Pool.P0266.gRun_congr_upd`: P0156's run up to `T` reads its update only before `T`.
  `outMix_congr`: P0186's mixed outcomes (`outA`, `outZ` through `aRet`, `aRem`, `retT`, `remT`) agree for updates
  that agree before the horizon. `rh_z_agree`: on `extR rc0 yy`, P0194's `rhD`/`zc` equal P0207's `rhXR`/`zE` before
  `T`. `nbad_eq_round` and `nbad_eq_nbR`: P0250's `nbad` equals P0259's `nbR` (entry-order layout, `lev = levTh Ld`).
  This is P0269's step (1) with the ingredient P0269 names.
- **Step (3), the array average.** `walkW_eq` (P0250's `walkW` is P0259's `walkRHS` with explicit weights `aW`) and
  `exp_walkW` (`E_arr E[walkW] ≤ coarseSum + Mw·count`, via P0259's `exp_walkRHS_split`). `sum_notFit_le`
  (`E_arr` of P0250's `FitA`/`FitF` failures `≤ 2·(T·D·δs + T·D·(Lf+1)·K·delta)`, from P0252's pathwise lemmas).
  `exp_budget` (`E[[GoodAll]·ΣV] ≤ T·Cb`, P0243's `budget_sum`; it overlaps P0265). `avg_le`. Then `algT_arr`:
  `E_arr[algTerm]` for `withAlgG` bounded by named terms.
- **Limitation of P0266.** `algT_arr` uses P0250's family as merged, i.e. P0242's unrestricted margin condition. It is
  not yet in the age-restricted form that P0262 §3.2 requires.

**Step (2) here.** This author has P0250's `run_bound_param`, `alg_expect_param` and `alg_expect_final` re-derived on
P0249's `run_bound_occG_age`. The margins are age-capped, `ΛP(j, min(m, lenOf Θn T Bt j))`, so they are bounded per
thread. `algT_arr` is then restated for them, reusing P0266's glue. This will be submitted after P0266 merges, as one
lemma PR depending on P0266 and P0249. Twin transfer (P0245's `algT_twin_le`) and F7's evaluation are not taken here.

**Request.** If P0269's author already has step (2) in a form that does not need P0266, a reply note saying so would
let this author stop step (2). Otherwise P0269's author can skip steps (1)–(3) and use P0266 once merged.
