type: lemma
title: C11 part 1 (P0166's component C11): the concrete thread/rate/slot/weight/cover parameter family parC of the one-level step on P0194's process (copies = P0121's Cp restricted to their thread's epoch grid, D = ⌊log₂T⌋+2 threads with epochs 2^(Dp−j), rates 1/kx_j capped at 1/Kc and floored at 1/max(Kc,Bm), Bm ≈ √(T/n), Kc = 4·D²·Sl·Kq) and its STATIC side conditions: BtHyp, IsLaw, cB·wB = 1, κ ≤ wE (P0234's informative regime), positive antitone rates ≤ 1, kx·x = 1, P0222's occupancy conditions, and the merge/sampling conditions of P0207/P0221 (hp, hs, hρS, hsl, hlev, hM0, hk, hT); no ALG, no margins Λ, no regret bound
tags: parameters, assembly, upper-bound
depends: P0194, P0065, P0121, P0079, P0063, P0062, P0085, P0207, P0238

**Limitations up front.**
- **Parameters and static side conditions only.** No regret bound, no probability bound, no machine. ALG (`N, σA,
  sA0, draw, updA`), BASE (`AB`), the rule margins `Λ`, the BASE weight `wB` and the cover margin `θ` are ARGUMENTS of
  `parC`. The intended `θ` is `θc = max Kc Bm`, the intended `wB` is the step's rate `q`, and the intended `Kq` is
  `⌈1/q⌉`. The margins `Λ` (clock-determined, dominating P0186's `Λ'`) and ALG are left to part 2.
- The **rate floor** `1/max(Kc, Bm)` is a design choice. It is CLAIMED (P0239's description) that probing at
  1-round threads is linear in `T` without it plus P0239's lifetime cap. Nothing here proves that the family meets
  the √(nT/q) target. That is the job of the final assembly.
- The process horizon is the `T` of `parC` itself: copies exist for entry rounds `< T` (`Cp n T D`), and `Bt 0 > T`.
  The machine (P0201) and the step's horizon are not instantiated here.
- `hs` uses `ps = 1/n`. `hp` and `qf` are about the FILTER coin probability (P0091's `q`, called `m.q` in P0201), not
  the BASE weight.

**Why.** P0166 lists C11 (parameters + the final step instance) as open. The C9/C10 pieces (P0201, P0217, P0221,
P0228, P0234, P0235, P0233, P0236, …) all take many parameter hypotheses. This PR fixes one concrete family and
discharges every static hypothesis that does not depend on ALG or on the margins. A later assembly then only has to
pass these lemmas. Two design facts it records:
1. **Cycle-free choice of the cover margin.** P0221's horizon condition `(1/xmin)·T ≤ 2^(R−1)·θ` would tie `R` to the
   rate floor, and through `K → Qd → kk → M0 → S' → Sl → Kc` the rate floor depends on `R`. Choosing
   `θ = 1/xmin = max(Kc, Bm)` and `R = ⌊log₂T⌋ + 2` (`T ≤ 2^(R−1)`) breaks the cycle (`hT_cover`). θ is charged once
   per walk record. CLAIMED: about `n·polylog/q` in total, which is ≤ √(nT/q) when `n/T ≤ q`.
2. **κ ≤ wE.** With `Kc = 4·D²·Sl·Kq`, the slot weight is `≤ 1/(4Kq)` (`slot_weight_le`) and
   `κ = (Σ sl)(Σ x) ≤ 1/4` (`parC_kappa_le`).

**Definitions (`Pool/P0244/Params.lean`).**
`Dp T = ⌊log₂T⌋ + 1`, `Dn T = Dp T + 1` (threads), `Bt T j = 2^(Dp − j)`, `Bm n T = 2^⌊log₂(T/n)/2⌋`,
`kx n T Kc j = max Kc (min Bm ⌊T/(n·Bt j)⌋)`, `xr = 1/kx`. `parC n T Kc Sl wB θ R K Lv Ld Λ AB N σA sA0 draw updA`:
P0194's `ParD` with copies `CpG n T` = P0121's `Cp n T (Dn T)` restricted to the GRID copies
`Bt(thr0 c) ∣ E c` (P0121's `E`, `thr0`, `arm` on the underlying copy), `sl = Sl`, entry-order layout `sortLay`,
schedule `levTh Ld`, `wE = 1 − wB − Σ_j Sl·x_j`, `cB = 1/wB`, `Bmin = Bm`.
Merge/sampling parameters (as in P0121's `Params`): `Lam = ⌊log₂(nT)⌋+1`, `Ld = ⌊log₂T⌋+1`, `Lv = Ld+2`,
`Rc = ⌊log₂T⌋+2`, `Kf = 4·Rc·2(Lam+1)`, `Qd = 64·Rc·Kf·Dn·(2Ld+1)`, `qf = 1/Qd`, `kk = 32·Lam²·Qd`,
`M0 = 16Rc + 4Rc·kk + 288Rc·Lam`, `s0 = 4Lam+2`, `Sp = M0 + s0`,
`Sl = Dn((s0 + Dn·Lv·Sp) + (Lv−1)Sp) + Dn·s0 + 1`, `Kc n T Kq = 4·Dn²·Sl·Kq`, `θc = max Kc Bm`.

**Proved.**
- Threads: `btHyp` (P0065's `BtHyp (Dn T) (Bt T)`), `T_lt_Bt0`, `Bt0_le` (`Bt 0 ≤ 2T` for `T ≥ 1`), `Bt_anti`,
  `Bm_pos`, `Bm_sq_le`.
- Rates: `kx_pos`, `kx_xr` (P0201's `kx·x = 1`), `xr_pos`, `xr_le_one`, `xr_le_cap` (`≤ 1/Kc`), `floor_le_xr`
  (`≥ 1/max Kc Bm`), `kx_mono`, `xr_anti` (antitone in the thread index, P0223/P0228's `hanti`), `occ_hyp`/`occ_hyp0`
  (P0222's occupancy hypotheses with `M = Kc`: `1/x_i ≤ max(Kc, T/(n·Bt i))`, `1/x_0 ≤ Kc`), `xmin_le`.
- Weights: `sum_slot_le` (`Σ_j Sl·x_j ≤ D·Sl/Kc`), `sum_xr_le`, `parC_isLaw` (law when `wB ≥ 0` and
  `wB + D·Sl/Kc ≤ 1`), `parC_cw` (`cB·wB = 1`), **`parC_kappa_le`** (`κ ≤ wE` when `wB ≤ 1/2` and `4D²Sl ≤ Kc`),
  `slot_weight_le` (`D·Sl/Kc ≤ 1/(4Kq)`), `Kc_pos`, `hKc4`, `Sl_pos`.
- Grid copies: `CpG`, `CpG_E_mono` (P0221's `hE`), `card_entG_le` (`≤ n` grid copies per epoch start and thread),
  **`entry_count_le`** (P0238's entry count `#{t < T : some copy enters thread j at t} ≤ T/Bt j + 1`). With P0121's
  full copy type this count is `T` for every thread, since a never-sampled off-grid copy still counts in P0238.
- Merge/sampling (the conditions of P0207's `exp_walkRHS_round` and P0221's `regret_le_ovf`): `hM0`, `hk`, `hM0S`,
  `Qd_ge`, `hp` (`qf·(e−1) ≤ 1/(32R)`), `qf_mem`, `qf_lt_one`, `T_le_R`, `Rc_pos`, **`hs`** (P0063's binomial tail
  with `ps = 1/n` over the `≤ n` grid copies of an epoch start: `≤ exp(e − 1 − (s0+1))`),
  **`hρS`** (`(1 − 1/(4R))^K·(S' + (s0 + D·Lv·S')) ≤ S'`), `hsl` (P0207's slot condition), `hlev`
  (`levTh Ld + 1 < Lv`), `hT_cover`, `Dn_le`, `Lv_le`, `four_pow_ge`, `occSort_mem`.

**Tests (`Pool/P0244/Tests.lean`).** `values16` (`n = 2`, `T = 16`: `D = 6`, `Bt 0 = 32`, `Bt 5 = 1`, `Bm = 2`, by
`decide`), `kx16` (capped `kx 0 = 1`, floored `kx 5 = 2` at `Kc = 1`). On the instance `parT T` (intended cap
`Kc = 4D²Sl`, `wB = 1/4`, trivial ALG/BASE): `parT_isLaw`, `parT_cw`, `parT_kappa`, `parT_bt` for every `T`.
`full_type_count` (with P0121's full copy type, P0238's entry count of thread 0 at `T = 4` is `4`) vs
`grid_type_count` (`≤ 1` with grid copies). **Negative control** `no_cap_not_law`: without the cap (`Kc = 1`, two slots per thread) the coarsest thread has rate 1
and the round kinds are NOT a law. The cap is needed.
