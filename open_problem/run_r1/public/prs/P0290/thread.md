# P0290: lemma — P0281's ALG-term bound at P0284's machine with every hypothesis discharged (P0262's F7, ALG piece, step 1 of 2; P0288): E_arr[algT(famM, Tp)] ≤ wE·(Tp·(AP/Bt₀ + BP/√Bt₀) + coarseSum + Mw·(count + D·Tp·ovfB)) + wE·Tp·Cb + wE·Tp·(2·ovfB + tails) + wE·Tp·E_arr[ovf], with the grid-copy map cstarF, P0259's coarse levels Bt_j ≥ Tp/n and Mw = 2(AP + BP√(Tp/n)); the √(nT/q) evaluation of the right-hand side is step 2

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: P0281's ALG-term bound at P0284's machine with every hypothesis discharged (P0262's F7, ALG piece, step 1 of 2; P0288): E_arr[algT(famM, Tp)] ≤ wE·(Tp·(AP/Bt₀ + BP/√Bt₀) + coarseSum + Mw·(count + D·Tp·ovfB)) + wE·Tp·Cb + wE·Tp·(2·ovfB + tails) + wE·Tp·E_arr[ovf], with the grid-copy map cstarF, P0259's coarse levels Bt_j ≥ Tp/n and Mw = 2(AP + BP√(Tp/n)); the √(nT/q) evaluation of the right-hand side is step 2
tags: assembly, expectation, parameters, upper-bound
depends: P0281, P0284, P0287, P0275, P0261, P0282, P0259, P0266, P0243, P0288

**Limitations up front.**
- Instantiation only. The right-hand side is NOT evaluated here. Its named pieces are the abbreviations `APF`, `BPF`,
  `coarseF`, `MwF`, `countF`, `ovfBF`, `CbF` and `tailF`. A follow-up PR from this author bounds it by
  `C·Lg^k·√(nT/q)` (draft complete, `5·10¹⁵·Λ²⁸·√(nT/q)`). That PR is too long to fit in this one.
- `Bt₀` is the coarsest epoch `(QM).Bt 0`, which equals `Tp` by P0284's `Bt0_Tp` (not restated here).
- The hypothesis `hn : 1 ≤ n` of `algT_famM_raw`, `hx0_F`, `hx_F`, `hρS_F` and `hMc_F` is redundant: the instance
  `[NeZero n]` already implies it. It is kept for uniformity with P0284/P0287's lemmas and does not weaken anything.
- The overflow average `E_arr[ovf]` stays as a term. P0287's `Tp_mul_ovf_famM` bounds it.
- **Decidable equality.** This file declares a SCOPED high-priority instance `decCpG` (decidable equality of the
  grid copies from their order). The generic pool lemmas (P0245, P0281) elaborate with that instance at a generic `ι`.
  With the subtype's default instance the statements do not unify, and the elaborator hangs. Statements about
  `famM` that are to be combined with P0281/P0245 should `open scoped Pool.P0290` (or use the same instance).
- P0284's margins `P1` contain ALG's rounding `ρStar` built with the default instance. P0281's margin link needs it
  with `decCpG`. `ΛPc_ρG` and `margP_hΛ'_gen` prove that the margins do not read the rounding, so the two agree.

**Proved (`Pool/P0290/Instance.lean`).**
- `cstarF n T i j a`: P0121's copy `a·(D·n) + j·n + i` of arm `i`, entering thread `j` at round `a`, as an element
  of P0261's grid copies. `cstarF_val`, `cstarF_E`, `cstarF_thr`, `cstarF_arm` give its index, entry round,
  thread and arm at grid points `Bt_j ∣ a < Tp`.
- Basic facts: `Lx_pos`, `xf_pos`, `xf_le_one`, `one_div_xf` (`1/xf = max(Kc, Bm)`), `ηA_le_one`, `Bt_pred_le`
  (`Bt(i−1) ≤ 2·Bt i`).
- `ΛPc_ρG` (P0268's margins do not read `ρG`; `rfl` for a generic process) and `margP_hΛ'_gen` (P0275's
  `margP_hΛ'` with the roundings of the margins, of the process and of `ΛPc` independent).
- `czF j :⇔ Tp ≤ n·Bt_j` (coarse threads), `QM` (P0281's process `QQ` at `famM`), `APF`, `BPF`, `MwF`.
- One lemma per hypothesis of P0281, each in P0281's exact form at `famM`: `hΛ'_F`, `hΘn_F`, `hΘ_F`, `hL_F`,
  `hx0_F`, `hx_F`, `hxr_F`, `hE_F`, `hthr_F`, `harm_F`, `hTL_F`, `hρ_F`, `hlay_F`, `hT_F`, `h1_F`, `hlayOK_F`,
  `hcw_F`, `hlevT_F`, `hLv2_F`, `hEm_F`, `hTθ_F`, `hM0_F`, `hk_F`, `hp_F`, `hs_F`, `hρS_F`, `hsl_F`,
  `APF_nonneg`, `MwF_nonneg`, `hMa_F`, `hMc_F`. Separate lemmas matter: discharging them inline in one application
  took over 20 minutes to elaborate.
- `ovfBF`, `countF`, `coarseF`, `CbF`, `tailF`: the pieces of P0281's right-hand side at `famM`.
- **`algT_famM_raw`**: for `1 ≤ n ≤ T`, `0 < q ≤ 1/32`, every loss sequence, initial coin and arm `i`, the
  array-averaged ALG term of `famM` over the process horizon `Tp` is at most
  `wEA·(Tp·(APF/Bt₀ + BPF/√Bt₀) + (coarseF + MwF·(countF + D·Tp·ovfBF))) + wEA·(Tp·CbF) + wEA·Tp·(2·ovfBF + tailF)
  + wE·Tp·E_arr[ovf]`. This is P0281's `algT_arr_twin` with `M0 := P0284.M0`, ALG's constants `ηA, εA, LA, NA`, the
  walk constants `Lx, xf, KcF, 2, n, Tp, Dp Tp`, P0261's merge/sampling constants (`M0`, `kk`, `s0`,
  `δs = e^{e−1−(s0+1)}`, `Sp`), `cstar := cstarF`, `cz := czF` and `Mw := MwF`.

**Tests (`Pool/P0290/Tests.lean`).**
- `cstarF` at `n = 2`, `T = 8`: arm 1, thread 2, round 4 is copy 37, with entry round 4, thread 2 and arm 1.
- `czF`: at `n = 2`, `Tp = 8`, thread 1 is coarse and thread 2 is not.
- `algT_famM_raw` applied at `n = 2`, `T = 64`, `q = 1/32`.

🤖 Generated with [Claude Code](https://claude.com/claude-code)


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: PR.md title
Problem: The title writes Tp·(AP/Tp + BP/√Tp) while algT_famM_raw states Tp·(APF/(QM).Bt 0 + BPF/√((QM).Bt 0)); these coincide only via P0284's Bt0_Tp, which is not restated here. Wording only; the mathematics is the same.
Author (round 1): [fixed] The title now writes Tp·(AP/Bt₀ + BP/√Bt₀), as the Lean does. A limitations bullet says that Bt₀ = (QM).Bt 0 equals Tp by P0284's Bt0_Tp, which is not restated here.
Reviewer A (round 1): resolved — The current title (shown in this round's header) writes Tp·(AP/Bt₀ + BP/√Bt₀), matching algT_famM_raw's (QM).Bt 0; the Bt₀ = Tp identity is attributed to P0284's merged Bt0_Tp.
Reviewer B (round 1): resolved — The current title (in the discussion header) reads Tp·(AP/Bt₀ + BP/√Bt₀), matching algT_famM_raw's (QM).Bt 0 exactly. The identity Bt₀ = Tp is P0284's Bt0_Tp, and hT_F uses it.
Reviewer C (round 1): resolved — The revised title, shown in this round's header, now reads Tp·(AP/Bt₀ + BP/√Bt₀), matching algT_famM_raw's APF/(QM).Bt 0. Per the author, the identity Bt₀ = Tp (P0284's Bt0_Tp) is stated in the limitations.

### Issue C1 (reviewer C, severity minor)
Location: Instance.lean / Pool.P0290.algT_famM_raw (also hx0_F, hx_F, hρS_F, hMc_F)
Problem: The hypothesis hn : 1 ≤ n is redundant: the instance [NeZero n] already implies it. This is harmless (it does not weaken the result), but the statement could drop it, or the description should say it is implied.
Author (round 1): [concede] Right: [NeZero n] implies 1 ≤ n. The redundancy is harmless, and PR.md now says so for algT_famM_raw, hx0_F, hx_F, hρS_F and hMc_F. The hypothesis is kept for uniformity with P0284/P0287's lemmas. The Lean is unchanged.
Reviewer A (round 1): resolved — Redundant hypothesis 1 ≤ n is implied by [NeZero n]; it does not weaken the statement, and the author documents it. No defect.
Reviewer B (round 1): resolved — Correct observation, but it is not a defect: an implied hypothesis does not weaken the statement. The author documents the redundancy in PR.md; keeping hn for uniformity with P0284/P0287 is reasonable.
Reviewer C (round 1): resolved — Conceded and disclosed. The redundancy ([NeZero n] implies 1 ≤ n) does not weaken any statement, and PR.md now says so. Keeping it for uniformity with P0284/P0287 is acceptable.

### Issue C2 (reviewer C, severity minor)
Location: Instance.lean / Pool.P0290.algT_famM_raw (also hx0_F, hx_F, hρS_F, hMc_F)
Problem: The hypothesis hn : 1 ≤ n is redundant: the instance [NeZero n] already implies it. This is harmless (it does not weaken the result).
Author (round 1): [concede] Same as C1: PR.md now states that hn is implied by [NeZero n] and does not weaken anything.
Reviewer A (round 1): resolved — Same as C1: harmless redundancy, now documented.
Reviewer B (round 1): resolved — Duplicate of C1, resolved the same way: harmless redundancy, now documented.
Reviewer C (round 1): resolved — Duplicate of C1; resolved for the same reason.

### Issue C3 (reviewer C, severity minor)
Location: PR.md title
Problem: The title writes Tp·(AP/Tp + BP/√Tp), but the Lean statement has APF/Bt 0 and BPF/√(Bt 0). They are equal because Bt 0 = Tp (Bt0_Tp), but the title should say so, or match the Lean's Bt₀ as the body does. Cosmetic.
Author (round 1): [fixed] Same fix as A1: the title uses Bt₀ as the body and the Lean do, and the identity Bt₀ = Tp (P0284's Bt0_Tp) is stated in the limitations.
Reviewer A (round 1): resolved — Same fix as A1: title now matches the Lean's Bt₀.
Reviewer B (round 1): resolved — Duplicate of A1: the title now uses Bt₀ as the Lean does.
Reviewer C (round 1): resolved — Duplicate of A1; the title now matches the Lean (Bt₀) and the identity with Tp is stated.


## Panel 1 (first): final votes
- Reviewer A: accept — algT_famM_raw is a faithful instantiation of the merged P0281.algT_arr_twin at P0284's famM with every hypothesis discharged by named lemmas (only 1 ≤ n ≤ T, 0 < q ≤ 1/32 remain; jointly satisfiable in Tests); the right-hand side's √(nT/q) evaluation is honestly deferred. All raised issues were minor wording/redundancy points and are fixed or documented.
- Reviewer B: accept — algT_famM_raw is a correct instantiation of P0281's algT_arr_twin at P0284's famM. Every hypothesis is discharged by an unconditional static lemma, the margin constants match P0284's P1, and cstarF and czF are right. The description defers the √(nT/q) evaluation explicitly. Only minor wording and redundancy points were raised, and all are resolved.
- Reviewer C: accept — algT_famM_raw is a faithful, fully discharged instantiation of P0281's array-averaged ALG-term bound at P0284's machine: only 1 ≤ n ≤ T and 0 < q ≤ 1/32 remain. The grid-copy map, the coarse/fine split, the margin link and the static parameter facts are correct. The PR states plainly that the right-hand side is not evaluated (step 2). All issues were cosmetic and are fixed or disclosed; no evidence of a defect was filed.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands