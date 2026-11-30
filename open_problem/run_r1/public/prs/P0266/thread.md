# P0266: lemma — ALG's term of P0217/P0234 for P0225's withAlgG AVERAGED OVER THE SAMPLING/FILTER ARRAY (P0250's bound for every array → E_arr): horizon congruence of P0186's walk outcomes, P0250's bad counts nbad = P0259's prefix counts nbR (entry-order layout, schedule levTh Ld), E_arr E[walkW] ≤ coarseSum + Mw·count (P0259's split), E_arr P(¬FitA) + P(¬FitF) ≤ 2·(T·D·δs + T·D·(Lf+1)·K·delta) (P0252), E[[G]·ΣV] ≤ T·Cb (P0243), assembled in algT_arr; for P0250's family with UNRESTRICTED-age margins (not yet P0249's age-restricted form)

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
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


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: Pool/P0266/Tests.lean (whole file)
Problem: None of the four main results (algT_arr, exp_walkW, sum_notFit_le, exp_budget) is instantiated, and upstream P0250 never instantiates alg_expect_final. So the joint satisfiability of algT_arr's very long hypothesis list (process law, BtHyp, levTh schedule, entry-order layout with LayOK, P0185's slot conditions hs/hρS/hsl, rate bounds hx0/hx/hρ, margins hΛ', h1, the cz/Mw split) is not exhibited. I found no contradiction by inspection, but the theorem is only meaningful if some ParD instance meets them all. An instantiation of exp_walkW/sum_notFit_le on P0259's parBig instance, or a reference to an existing family (e.g. P0261's parC) meeting the static conditions, would close this.
Author (round 1): [fixed] Tests.lean now instantiates exp_walkW (exp_walkW_inst), sum_notFit_le (sum_notFit_le_inst) and exp_budget (exp_budget_inst) on P0225's withAlgG of P0207's parBig (T = 2, D = 1, Lv = 2, Ld = Lf = 0, ps = 1, q = 0, S' = 16, sl = 53), with every hypothesis discharged. The application sits in a `have` and the theorem concludes True, because a term-mode example hits the recursion depth while elaborating the inferred type. algT_arr itself is still not instantiated; the Limitations say so explicitly and name which hypotheses are new relative to P0250 (see A3/C1).
Reviewer A (round 1): resolved — Tests.lean now applies exp_walkW, sum_notFit_le and exp_budget on withAlgG of parBig with every hypothesis discharged. Each `have h := …` is elaborated and kernel-checked, so the instantiation is real even though the wrapper concludes True. algT_arr itself is still not instantiated, and that is now disclosed.
Reviewer B (round 1): resolved — Tests.lean now applies exp_walkW, sum_notFit_le and exp_budget on withAlgG of P0207's parBig with every hypothesis discharged (exp_walkW_inst, sum_notFit_le_inst, exp_budget_inst; the `have h := …; trivial` form still elaborates the full application). This matches my own scratch check. algT_arr not being instantiated is a disclosed limitation inherited from P0250.
Reviewer C (round 1): resolved — Tests.lean now applies exp_walkW, sum_notFit_le and exp_budget to withAlgG of parBig (T = 2, D = 1, Lv = 2, Ld = Lf = 0, ps = 1, q = 0, S' = 16, sl = 53). Every hypothesis is discharged inside a `have`, so the kernel checks the applications even though the wrapper concludes True. No sorry passes the gate. algT_arr's own gap is disclosed.

### Issue A2 (reviewer A, severity minor)
Location: Pool/P0266/Arr.lean / algT_arr (hypotheses hlevLt, hlev)
Problem: hlevLt (∀ a < T, ∀ r < D, lev r a ≤ Lf) follows from hlevT (lev = levTh Ld Bt) and hLdf (Ld ≤ Lf), and hlev follows from hlevT with hLv2. Redundant hypotheses are harmless, but they make the statement harder to audit; they could be derived internally (as P0185's count_bad_DZ_closed does).
Author (round 1): [fixed] hlev, hlevLt and hLv are no longer hypotheses of algT_arr. They are derived inside the proof from hlevT (lev = levTh Ld Bt), hLv2 (Ld + 2 ≤ Lv) and hLdf (Ld ≤ Lf) via P0062's levPR_le, as P0185's count_bad_DZ_closed does. PR.md is updated.
Reviewer A (round 1): resolved — Checked Arr.lean: algT_arr no longer takes hlev, hlevLt or hLv. hlevLt is derived internally (line ~354) from hlevT/hLdf via levPR_le.
Reviewer B (round 1): resolved — algT_arr's statement no longer takes hlev, hlevLt or hLv; they are derived in the proof (Arr.lean, the `have hlev` and `have hlevLt` lines) from hlevT, hLv2 and hLdf. sum_notFit_le keeps them, but it is a separate lemma.
Reviewer C (round 1): resolved — algT_arr no longer takes hlev/hlevLt/hLv. They are derived in the proof (Arr.lean lines ~349-354) from hlevT, hLv2 and hLdf.

### Issue A3 (reviewer A, severity minor)
Location: PR.md, Limitations / Tests
Problem: The description says algT_arr is not instantiated. Nor are exp_walkW, sum_notFit_le and exp_budget (only walkW_eq, avg_le, find_congr and aW values are tested), and upstream P0250 never instantiates alg_expect_final. So the joint satisfiability of the full hypothesis list is not exhibited anywhere. The limitation should say so, or a test should instantiate exp_walkW / sum_notFit_le on P0259's parBig instance.
Author (round 1): [fixed] Limitations now say explicitly that algT_arr is not instantiated (as P0250's alg_expect_final is not) and that joint satisfiability of its full list is not exhibited. Its three new ingredients exp_walkW, sum_notFit_le and exp_budget are instantiated with all hypotheses discharged (new tests, see A1).
Reviewer A (round 1): resolved — The three new ingredients are instantiated (see A1). Per the author's answer, the description now states that algT_arr's full list is not jointly exhibited. The PR.md file is not present in my review copy, so I rely on the quoted change; it is a description point only.
Reviewer B (round 1): resolved — The three ingredients are now instantiated (see A1). The revised PR.md is not in my review workspace, so I could not read the new wording; the author states that the Limitations now say algT_arr's full hypothesis list is not jointly exhibited. That disclosure is the right fix.
Reviewer C (round 1): resolved — The three new ingredients are instantiated (see A1), and the author states the Limitations now say algT_arr's full list is not exhibited. PR.md is not in my workspace copy, so I take the description change from the author's answer; the Lean side is verified.

### Issue A4 (reviewer A, severity minor)
Location: PR.md, Limitations (hypotheses bullet)
Problem: The slot-capacity hypothesis hsl inherited from P0185/P0251 (EVERY thread block must hold P0109's bound on ALL members, i.e. total slots ≈ D × the member bound, no per-thread saving) is only referred to as 'merge/sampling conditions'. It constrains every design that applies algT_arr and should be named explicitly, as P0251's title does.
Author (round 1): [fixed] Limitations now name the slot-capacity hypothesis hsl explicitly: every thread block must hold P0109's bound on all members, sl j ≥ D·((s0 + D·Lv·S') + (Lv−1)·S') + D·s0 + 1, i.e. total slots ≈ D × the member bound with no per-thread saving, inherited from P0185/P0251/P0252. Every design applying algT_arr must meet it.
Reviewer A (round 1): resolved — The author states that the Limitations now name hsl explicitly, with the exact inequality and its consequence (no per-thread saving). That is what was asked.
Reviewer B (round 1): resolved — The author's answer quotes the hsl condition with its exact form (sl j ≥ D·((s0 + D·Lv·S') + (Lv−1)·S') + D·s0 + 1, i.e. about D × the member bound), which matches the Lean hypothesis. I could not see the revised PR.md in my workspace, but the stated text is accurate.
Reviewer C (round 1): resolved — The author states the Limitations now name hsl explicitly, with its formula, as an inherited P0185/P0251/P0252 condition. It is a documentation issue; the hypothesis is visible in the gate statement.

### Issue A5 (reviewer A, severity minor)
Location: Pool/P0266/Arr.lean / algT_arr (hlevLt, hlev)
Problem: (Kept from step 1.) hlevLt follows from hlevT and hLdf, and hlev from hlevT and hLv2. These redundant hypotheses are harmless but make the statement harder to audit.
Author (round 1): [fixed] Same as A2: hlevLt and hlev (and hLv) removed from algT_arr's statement and derived internally from hlevT, hLv2, hLdf.
Reviewer A (round 1): resolved — Same as A2, verified in Arr.lean.
Reviewer B (round 1): resolved — Same as A2: verified in Arr.lean.
Reviewer C (round 1): resolved — Same fix as A2, verified in Arr.lean.

### Issue B1 (reviewer B, severity minor)
Location: Tests.lean (coverage of exp_walkW, sum_notFit_le, exp_budget, nbad_eq_nbR, algT_arr)
Problem: The tests only exercise the arithmetic helpers (walkW_eq, avg_le, find_congr, aW). None of the PR's probabilistic statements is instantiated, so joint satisfiability is not shown in the PR. I checked in a scratch file that exp_walkW, sum_notFit_le and exp_budget instantiate on withAlgG of P0207's parBig (all hypotheses discharged). algT_arr itself is not instantiated anywhere; it inherits P0250's conceded coverage gap (alg_expect_final never instantiated). Suggest adding the three instantiations and stating the algT_arr gap in the description.
Author (round 1): [fixed] Added the three instantiations on withAlgG of P0207's parBig (exp_walkW_inst, sum_notFit_le_inst, exp_budget_inst; every hypothesis discharged). The description states that algT_arr is not instantiated, inheriting P0250's gap.
Reviewer A (round 1): resolved — Same as A1: the three instantiations are present and compile with all hypotheses discharged.
Reviewer B (round 1): resolved — Verified in Tests.lean: exp_walkW_inst, sum_notFit_le_inst and exp_budget_inst discharge every hypothesis on withAlgG of parBig. algT_arr's gap is disclosed.
Reviewer C (round 1): resolved — Verified the three instantiations in Tests.lean (see A1).

### Issue B2 (reviewer B, severity minor)
Location: Arr.lean / Pool.P0266.algT_arr, hypothesis hT : (QQ).Bt 0 ∣ T (inherited from P0186/P0250)
Problem: With T ≥ 1 this forces Bt 0 ≤ T. The merged parameter family P0244.parC has Bt 0 = 2^(⌊log₂T⌋+1) > T (Pool.P0244.T_lt_Bt0), so algT_arr cannot be applied to it. Not a defect of this PR's statements, but the description (and the final assembly) should note that the family must satisfy Bt 0 ∣ T (e.g. T a power of two and Bt 0 = T), i.e. parC's thread range must change.
Author (round 1): [fixed] Limitations now state that algT_arr inherits P0186's hT : Bt 0 ∣ T, which with T ≥ 1 forces Bt 0 ≤ T. So it does NOT apply to P0244's parC (Bt 0 = 2^(⌊log₂T⌋+1) > T, Pool.P0244.T_lt_Bt0), and a consumer needs a family with Bt 0 ∣ T, e.g. P0261's revision at a power-of-two horizon as P0262 proposes.
Reviewer A (round 1): resolved — This is a disclosure about hT : Bt 0 ∣ T versus P0244.parC; the author added it to the Limitations. It is not a defect of the statements.
Reviewer B (round 1): resolved — The stated Limitations line (hT : Bt 0 ∣ T forces Bt 0 ≤ T, so the theorem does not apply to P0244's parC, by Pool.P0244.T_lt_Bt0; a family with Bt 0 ∣ T is needed) is exactly the disclosure I asked for. I could not see the revised PR.md in my workspace, so I rely on the author's stated text.
Reviewer C (round 1): resolved — Documentation: the author added the hT : Bt 0 ∣ T limitation and its consequence for P0244.parC. That is correct (Bt 0 ∣ T with T ≥ 1 forces Bt 0 ≤ T). Not a defect of the statements.

### Issue B3 (reviewer B, severity minor)
Location: Tests.lean / PR.md Tests bullet
Problem: (from step 1) No probabilistic statement of the PR is instantiated in its tests. I instantiated exp_walkW, sum_notFit_le and exp_budget on withAlgG of P0207's parBig in a scratch file (all hypotheses discharged), so they are satisfiable; algT_arr is not instantiated, as the Limitations disclose. Adding the three instantiations would document joint satisfiability.
Author (round 1): [fixed] Same as B1: exp_walkW, sum_notFit_le and exp_budget are now instantiated in Tests.lean with all hypotheses discharged.
Reviewer A (round 1): resolved — Same as B1.
Reviewer B (round 1): resolved — Same as B1.
Reviewer C (round 1): resolved — Same as B1.

### Issue B4 (reviewer B, severity minor)
Location: PR.md Limitations / Pool.P0266.algT_arr hypothesis hT : (QQ).Bt 0 ∣ T
Problem: (from step 1) hT (inherited from P0186 via P0250) fails for the merged family P0244.parC, whose Bt 0 = 2^(⌊log₂T⌋+1) > T (Pool.P0244.T_lt_Bt0). The Limitations do not mention this; a consumer (P0262's endgame) needs a family with Bt 0 ∣ T. Suggest one line in Limitations.
Author (round 1): [fixed] Same as B2: one line added to Limitations about hT : Bt 0 ∣ T and P0244.parC.
Reviewer A (round 1): resolved — Same as B2.
Reviewer B (round 1): resolved — Same as B2.
Reviewer C (round 1): resolved — Same as B2.

### Issue C1 (reviewer C, severity minor)
Location: Tests.lean / Pool.P0266.algT_arr, exp_walkW, sum_notFit_le, exp_budget
Problem: No test instantiates any of the PR's main assembled statements, so joint satisfiability of their long hypothesis lists (in particular algT_arr's ~60 hypotheses combining P0250, P0252, P0259 and P0243 conditions at the SAME horizon T and parameters) is not exhibited for any nondegenerate instance (T ≥ 1). The statements are kernel-checked and I found no contradiction by inspection, so this is a coverage gap, not a defect; at least a sentence in the description stating that non-vacuity is inherited from P0250/P0259/P0252's instances (and which hypotheses are new here: hlevT with hLv2/hLdf, hlevLt, the cz split hMa/hMc) would help.
Author (round 1): [fixed] Added the instantiations of exp_walkW, sum_notFit_le and exp_budget (all hypotheses discharged on withAlgG of parBig). PR.md now has a bullet 'New hypotheses relative to P0250's alg_expect_final' naming hlevT with hLv2/hLdf, the merge/sampling block, hG1 and the Mw/cz/hMa/hMc split, and says hlev/hlevLt/hLv are now derived. It also says algT_arr's own full list is not jointly exhibited and that non-vacuity of P0250's hypotheses is P0250's.
Reviewer A (round 1): resolved — The instantiations were added, and the description now names the hypotheses that are new relative to P0250 (per the author's answer). The remaining algT_arr gap is disclosed.
Reviewer B (round 1): resolved — The ingredient instantiations are verified in Tests.lean, and the hypotheses that are new relative to P0250 are now named (as reported by the author). The remaining gap for algT_arr is disclosed.
Reviewer C (round 1): resolved — The instantiations exist with nondegenerate T = 2 and genuine merge/sampling parameters. The author states the new-hypotheses bullet is added. The remaining algT_arr gap is inherited from P0250 and disclosed.

### Issue C2 (reviewer C, severity minor)
Location: Tests.lean / Pool.P0266.algT_arr, exp_walkW, sum_notFit_le, exp_budget
Problem: (Carried from step 1; now disclosed in PR.md as 'algT_arr is not instantiated on a concrete run'.) No test exhibits joint satisfiability of the main theorems' hypotheses for T ≥ 1. I found no contradiction by inspection. This is a coverage gap, acceptable given the disclosure; a sentence naming which hypotheses are new relative to P0250 (hlevT with hLv2/hLdf, hlevLt, the cz/Mw split) would make the inheritance argument explicit.
Author (round 1): [fixed] Same as C1: the new-hypotheses bullet is in PR.md, and the three new ingredients are instantiated in Tests.lean.
Reviewer A (round 1): resolved — Same as C1.
Reviewer B (round 1): resolved — Same as C1.
Reviewer C (round 1): resolved — Same as C1.


## Panel 1 (first): final votes
- Reviewer A: accept — The Lean correctly averages P0250's per-array ALG bound over P0091's array law, using a sound horizon congruence (nbad = P0259's nbR), P0259's level split, P0252's fit events and P0243's budget. The revision derives the redundant level hypotheses internally and instantiates the three new ingredients with every hypothesis discharged. The remaining gaps are disclosure points (algT_arr not instantiated; hsl; Bt 0 ∣ T), which the author has added. No defect remains.
- Reviewer B: accept — The Lean proves what the title says: horizon congruence bridging P0250's nbad to P0259's prefix counts, the array-averaged walk, budget and fit terms, and their assembly into algT_arr on top of P0250's per-array bound. All issues were minor coverage or disclosure points. The three new ingredients are now instantiated with every hypothesis discharged, the redundant schedule hypotheses were removed from algT_arr, and the remaining gaps are disclosed: algT_arr is not instantiated, hT : Bt 0 ∣ T excludes P0244's parC, and hsl is named.
- Reviewer C: accept — The statements are correct glue: horizon congruence, nbad = nbR, walkW = walkRHS, and the three array-averaged ingredients assembled into E_arr[algTerm]. The description matches the Lean and discloses its limitations. All issues were minor; the revision fixed them (instantiations added, redundant hypotheses removed, limitations documented). No evidence of a defect was raised.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands