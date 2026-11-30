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
