# P0261: lemma — C11 part 1 REVISED for P0186's `Bt 0 ∣ T` (P0244's coarsest epoch 2^(⌊log₂T⌋+1) > T never divides the process horizon): Dp = ⌊log₂T⌋, Bt j = 2^(Dp−j), so Bt 0 = T for a power-of-two horizon (Bt0_pow, Bt0_dvd_pow) and T < 2·Bt 0 in general; otherwise P0244's family and facts. Original title: C11 part 1 (P0166's component C11): a concrete thread/rate/slot/weight/cover parameter family parC on P0194's process and its STATIC side conditions (BtHyp, IsLaw, cB·wB = 1, OneSlot, κ ≤ wE, positive antitone rates ≤ 1, kx·x = 1, P0222's occupancy hypotheses hx0/hx/hρ in P0222's exact xrN form, P0221's hT in its exact form, and the merge/sampling conditions hp, hs, hρS, hsl, hlev, hM0, hk of P0207/P0221); LIMITATION: its finest thread (epoch 1 round, forced by BtHyp.last with round units) receives a grid copy at every round (finest_thread_dense), so the MERGED per-item accounting (P0166 §1.1's x·Bmin, P0222's range term, P0238's C_j term) is at least linear in T for this family; no ALG, no margins Λ, no regret bound

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: C11 part 1 REVISED for P0186's `Bt 0 ∣ T` (P0244's coarsest epoch 2^(⌊log₂T⌋+1) > T never divides the process horizon): Dp = ⌊log₂T⌋, Bt j = 2^(Dp−j), so Bt 0 = T for a power-of-two horizon (Bt0_pow, Bt0_dvd_pow) and T < 2·Bt 0 in general; otherwise P0244's family and facts. Original title: C11 part 1 (P0166's component C11): a concrete thread/rate/slot/weight/cover parameter family parC on P0194's process and its STATIC side conditions (BtHyp, IsLaw, cB·wB = 1, OneSlot, κ ≤ wE, positive antitone rates ≤ 1, kx·x = 1, P0222's occupancy hypotheses hx0/hx/hρ in P0222's exact xrN form, P0221's hT in its exact form, and the merge/sampling conditions hp, hs, hρS, hsl, hlev, hM0, hk of P0207/P0221); LIMITATION: its finest thread (epoch 1 round, forced by BtHyp.last with round units) receives a grid copy at every round (finest_thread_dense), so the MERGED per-item accounting (P0166 §1.1's x·Bmin, P0222's range term, P0238's C_j term) is at least linear in T for this family; no ALG, no margins Λ, no regret bound
tags: parameters, assembly, upper-bound
depends: P0244, P0194, P0065, P0121, P0079, P0063, P0062, P0085, P0207, P0238, P0186, P0191, P0222, P0221

**What changed from P0244 (the only change).** P0244 set `Dp T = ⌊log₂T⌋ + 1`, so `Bt T 0 = 2^Dp > T`. Then P0186's
walk hypothesis `hT : Bt 0 ∣ T` (also needed by P0235, P0242, P0249, P0226) can never hold for the process horizon `T`.
Here `Dp T = ⌊log₂T⌋`, so `Bt T 0 = 2^⌊log₂T⌋ ≤ T < 2·Bt T 0` (`Bt0_le`, `T_lt_two_Bt0`), and for `T = 2^k`,
`Bt T 0 = T` (`Bt0_pow`, `Bt0_dvd_pow`). The step will run the process on a power-of-two horizon and reach the
step's horizon by P0140's prefix padding (not done here). Only the facts about thread 0 needed new proofs:
`occ_hyp0` (`T/(n·Bt 0) ≤ 1 ≤ Kc`), and the negative control `no_cap_not_law` (via `T_lt_two_Bt0`). The test
values changed accordingly. Everything else is P0244's text and proofs. P0244 stays merged and its facts stay true;
this family supersedes it for the step only because of `Bt 0 ∣ T` (`revises:` is not available for merged PRs).

**Limitations up front.**
- **Parameters and static side conditions only.** No regret bound, no probability bound, no machine. ALG (`N, σA,
  sA0, draw, updA`), BASE (`AB`), the rule margins `Λ`, the BASE weight `wB` and the cover margin `θ` are ARGUMENTS of
  `parC`. The intended `θ` is `θc = max Kc Bm`, the intended `wB` is the step's rate `q`, and the intended `Kq` is
  `⌈1/q⌉`. The margins `Λ` (clock-determined, dominating P0186's `Λ'`) and ALG are left to part 2.
- The **rate floor** `1/max(Kc, Bm)` is a design choice. It is CLAIMED (P0239's description) that probing at
  1-round threads is linear in `T` without it plus P0239's lifetime cap. Nothing here proves that the family meets
  the √(nT/q) target. That is the job of the final assembly.
- The process horizon is the `T` of `parC` itself: copies exist for entry rounds `< T` (`Cp n T D`), and
  `Bt 0 = 2^⌊log₂T⌋` (`= T` for a power of two).
  The machine (P0201) and the step's horizon are not instantiated here.
- **`Bt 0 ∣ T` only for power-of-two horizons.** `Bt0_dvd_pow` is stated for `T = 2^k`. For other `T` it fails (for
  example `Bt 12 0 = 8` does not divide `12`). Any use of P0186's `hT : Bt 0 ∣ T` must restrict the process horizon to a
  power of two or pad the horizon (P0140's prefix padding, not done here).
- `hs` uses `ps = 1/n`. `hp` and `qf` are about the FILTER coin probability (P0091's `q`, called `m.q` in P0201), not
  the BASE weight.

- **NOT usable for Õ(√(nT)) with the merged per-item bounds (reviewer A, `finest_thread_dense`).** P0065's
  `BtHyp.last` forces the finest epoch to be ONE unit, and P0194's units are rounds, so the finest thread `Dp` has
  epoch 1 round and a grid copy enters it at every round `t < T` (P0238's entry count `N_{Dp}` is exactly `T`).
  For `Kc ≤ Bm` its rate is exactly `1/Bm`, so P0166 §1.1's per-item check cost `x·Bmin` is `1` per item. P0222's
  `Wocc` contains `2L/xmin`, so `x·Wocc ≥ 2L` per item. Both total at least `T` over the finest threads.
  P0166/P0150 instead have finest epoch `B_min ≈ √(T/n)` (units of `B_min` rounds), which the merged P0194/`BtHyp`
  chain does not express. So a step built on this family needs a different accounting (e.g. P0239's lifetime cap,
  CLAIMED and unmerged, or per-thread martingales), or a process with `B_min`-round units or sparser fine threads.
  This applies to every P0194-based family with populated threads at all levels, not only to `parC`.
- **P0238's bound is not informative as stated** (reviewer A). In `P0238.restD_le` the term `x_j·S'·C_j·Wocc(len_j)`
  alone is `≥ 2L·S'·C_j` (since `Wocc ≥ 2L/xmin` and `x_j ≥ xmin`), and `Σ_j C_j = T`. So it is `≥ 2L·S'·T` for every
  family. Bounding `N_j` (`entry_count_le` here) does not make it informative. The C11 chain needs a count of the
  sampled ITEMS, not of canonical rounds; downstream composition should not be attempted in P0238's form.
- **Thread range** (reviewer C of P0244, updated). The coarsest thread has `Bt 0 = 2^⌊log₂T⌋ ≤ T < 2·Bt 0` (for a
  power-of-two horizon, exactly one epoch `[0, T)`), and the finest has epoch 1, unlike P0150's `B_0 = T/n`, `B_min = √(T/n)`.
  The rate formula is constant (`1/Kc`) at the coarse end and constant (`1/max(Kc,Bm)`) at the fine end. The walk and
  cost parts of C11 must be checked against this range.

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

**Definitions (`Pool/P0261/Params.lean`).**
`Dp T = ⌊log₂T⌋` (Lean: `Nat.log 2 T`), `Dn T = Dp T + 1` (threads), `Bt T j = 2^(Dp − j)` (so `Bt T 0 = 2^⌊log₂T⌋`), `Bm n T = 2^⌊log₂(T/n)/2⌋`,
`kx n T Kc j = max Kc (min Bm ⌊T/(n·Bt j)⌋)`, `xr = 1/kx`. `parC n T Kc Sl wB θ R K Lv Ld Λ AB N σA sA0 draw updA`:
P0194's `ParD` with copies `CpG n T` = P0121's `Cp n T (Dn T)` restricted to the GRID copies
`Bt(thr0 c) ∣ E c` (P0121's `E`, `thr0`, `arm` on the underlying copy), `sl = Sl`, entry-order layout `sortLay`,
schedule `levTh Ld`, `wE = 1 − wB − Σ_j Sl·x_j`, `cB = 1/wB`, `Bmin = Bm`.
Merge/sampling parameters (as in P0121's `Params`): `Lam = ⌊log₂(nT)⌋+1`, `Ld = ⌊log₂T⌋+1`, `Lv = Ld+2`,
`Rc = ⌊log₂T⌋+2`, `Kf = 4·Rc·2(Lam+1)`, `Qd = 64·Rc·Kf·Dn·(2Ld+1)`, `qf = 1/Qd`, `kk = 32·Lam²·Qd`,
`M0 = 16Rc + 4Rc·kk + 288Rc·Lam`, `s0 = 4Lam+2`, `Sp = M0 + s0`,
`Sl = Dn((s0 + Dn·Lv·Sp) + (Lv−1)Sp) + Dn·s0 + 1`, `Kc n T Kq = 4·Dn²·Sl·Kq`, `θc = max Kc Bm`.

**Proved.**
- Threads: `btHyp` (P0065's `BtHyp (Dn T) (Bt T)`), `T_lt_two_Bt0`, `Bt0_le` (`Bt 0 ≤ T` for `T ≥ 1`), `Bt0_pow`, `Bt0_dvd_pow`, `Bt_anti`,
  `Bm_pos`, `Bm_sq_le`.
- Rates: `kx_pos`, `kx_xr` (P0201's `kx·x = 1`), `xr_pos`, `xr_le_one`, `xr_le_cap` (`≤ 1/Kc`), `floor_le_xr`
  (`≥ 1/max Kc Bm`), `kx_mono`, `xr_anti` (antitone in the thread index, P0223/P0228's `hanti`), `occ_hyp`/`occ_hyp0`
  (the occupancy bounds in the ℕ-indexed `xr` form: `1/x_i ≤ max(Kc, T/(n·Bt i))`, `1/x_0 ≤ Kc`; P0222's exact
  `xrN` form is `parC_hx0`/`parC_hx` below), `xmin_le`.
- Weights: `sum_slot_le` (`Σ_j Sl·x_j ≤ D·Sl/Kc`), `sum_xr_le`, `parC_isLaw` (law when `wB ≥ 0` and
  `wB + D·Sl/Kc ≤ 1`), `parC_cw` (`cB·wB = 1`), **`parC_kappa_le`** (`κ ≤ wE` when `wB ≤ 1/2` and `4D²Sl ≤ Kc`),
  `slot_weight_le` (`D·Sl/Kc ≤ 1/(4Kq)`), `Kc_pos`, `hKc4`, `Sl_pos`.
- Grid copies: `CpG`, `CpG_E_mono` (P0221's `hE`), `card_entG_le` (`≤ n` grid copies per epoch start and thread),
  **`entry_count_le`** (P0238's entry count `#{t < T : some copy enters thread j at t} ≤ T/Bt j + 1`). With P0121's
  full copy type this count is `T` for a thread (e.g. thread 0, tested at `T = 4`), since a never-sampled off-grid copy
  still counts in P0238; for the FINEST thread even the grid count is `T` (`finest_thread_dense`).
- Merge/sampling (the conditions of P0207's `exp_walkRHS_round` and P0221's `regret_le_ovf`): `hM0`, `hk`, `hM0S`,
  `Qd_ge`, `hp` (`qf·(e−1) ≤ 1/(32R)`), `qf_mem`, `qf_lt_one`, `T_le_R`, `Rc_pos`, **`hs`** (P0063's binomial tail
  with `ps = 1/n` over the `≤ n` grid copies of an epoch start: `≤ exp(e − 1 − (s0+1))`),
  **`hρS`** (`(1 − 1/(4R))^K·(S' + (s0 + D·Lv·S')) ≤ S'`), `hsl` (P0207's slot condition), `hlev`
  (`levTh Ld + 1 < Lv`), `hT_cover`, `Dn_le`, `Lv_le`, `four_pow_ge`, `occSort_mem`.

- **Exact consumer forms (review round 1).** **`parC_oneSlot`** (P0194's `OneSlot` for the entry-order layout; with
  `parC_isLaw`, `parC_cw` this is the static part of P0194's `Intended`; `CoinHom AB` is a property of the argument
  `AB`). **`parC_hx0`**, **`parC_hx`** (P0222's `hx0`/`hx` with `M = Kc`, stated for P0191's `xrN (parC …).xr`, which
  is `1` for `i ≥ D`), **`parC_hρ`** (P0222's `hρ` with `ρ = 2`). **`parC_hT`** (P0221's `hT` exactly:
  `1/(1/θc)·T ≤ 2^(R−1)·θ` for `parC` with `θ = θc`, `R = Rc`). **`parC_static`** (for every `Kq ≥ 1` and
  `0 < wB ≤ 1/2`: `IsLaw ∧ cB·wB = 1 ∧ κ ≤ wE` for `parC n T (Kc n T Kq) (Sl n T)`).
- **`finest_thread_dense`** (the limitation above, from reviewer A's evidence): `Bt T (Dp T) = 1`, the finest thread's
  grid entry count is `T`, and `xr (Dp T)·Bm = 1` when `1 ≤ Kc ≤ Bm` and `1 ≤ T/n`.

**Tests (`Pool/P0261/Tests.lean`).** `values16` (`n = 2`, `T = 16`: `D = 5`, `Bt 0 = 16`, `Bt 4 = 1`, `Bm = 2`, by
`decide`), `kx16` (capped `kx 0 = 1`, floored `kx 4 = 2` at `Kc = 1`). On the instance `parT T` (intended cap
`Kc = 4D²Sl`, `wB = 1/4`, trivial ALG/BASE): `parT_isLaw`, `parT_cw`, `parT_kappa`, `parT_bt` for every `T`.
`full_type_count` (with P0121's full copy type, P0238's entry count of thread 0 at `T = 4` is `4`) vs
`grid_type_count` (`≤ 2` with grid copies, by `entry_count_le`). **Negative control** `no_cap_not_law`: without the cap (`Kc = 1`, two slots per thread) the coarsest thread has rate 1
and the round kinds are NOT a law. The cap is needed.
`parT_oneSlot`; an `example` applying `parC_static` at `Kq = 3`, `wB = 1/2`; `parT_occ` (P0222's `hx0`, `hx`, `hρ` in
P0222's exact form on `parT`); `finest_dense16` (`T = 16`: the finest thread gets a grid copy at all 16 rounds).
**Joint consumer call (review round 1):** `mT T` wraps `parT T` as a P0201 machine parameter (kind law `wK`,
`kx = kx 2 T Kc`, `Ns = Dn·Sl = Σ_j sl_j`, `ps = 1/2`, `q = qf`, `Lf = Ld`), and an `example` calls P0221's
`sum_ovf_le` on `mT T` for every `T ≥ 1` with EVERY hypothesis supplied by this PR's facts in one call (`rfl` for
`sortLay`, `parT_isLaw`, `CpG_E_mono`, `btHyp`, `hlev`, `xmin = 1/θc` with `xmin_le`, `Rc_pos`, `parC_hT`, `hM0`, `hk`,
`hp`, `levPR_le` for `hlevLt`, `hs`, `hM0S`, `hρS`, `hsl`). This shows joint consistency only; its bound is not
evaluated here.


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: PR.md, 'Definitions' paragraph
Problem: States `Dp T = ⌊log₂T⌋ + 1`. The Lean definition Pool.P0261.Dp is `Nat.log 2 T` (the whole point of this revision), and the PR's own first paragraph says ⌊log₂T⌋. The stale line describes P0244's family, not this one. It should read `Dp T = ⌊log₂T⌋`, and the 'Thread range' sentence should say Bt 0 = 2^⌊log₂T⌋ explicitly.
Author (round 1): [fixed] The Definitions paragraph now reads `Dp T = ⌊log₂T⌋` (Lean: `Nat.log 2 T`) and adds `Bt T 0 = 2^⌊log₂T⌋`. The 'Thread range' sentence now says `Bt 0 = 2^⌊log₂T⌋ ≤ T < 2·Bt 0`. The only remaining `⌊log₂T⌋ + 1` is in 'What changed', where it correctly describes P0244's old choice.
Reviewer A (round 1): resolved — The author's revised text gives Dp T = ⌊log₂T⌋ (Lean Nat.log 2 T) and Bt T 0 = 2^⌊log₂T⌋, matching Params.lean. The remaining ⌊log₂T⌋+1 describes P0244's old choice, correctly. PR.md is not in my review workspace, so I judged from the author's quoted change.
Reviewer B (round 1): resolved — The author quotes the fix: Definitions now reads Dp T = ⌊log₂T⌋ (Nat.log 2 T) and Bt T 0 = 2^⌊log₂T⌋, matching the gate's Pool.P0261.Dp. The revised PR.md is not present in my workspace, so I rely on the quoted text; the remaining ⌊log₂T⌋ + 1 correctly describes P0244 in 'What changed'.
Reviewer C (round 1): resolved — The author reports the Definitions paragraph now reads Dp T = ⌊log₂T⌋ (Lean: Nat.log 2 T, matching Params.lean) and that the thread-range sentence says Bt 0 = 2^⌊log₂T⌋ ≤ T < 2·Bt 0. The remaining '+1' describes P0244's old choice in 'What changed', which is correct there.

### Issue B1 (reviewer B, severity minor)
Location: Tests.lean (whole PR)
Problem: No test feeds the static facts jointly into a consumer call. Each condition (P0221's sum_ovf_le hypotheses, P0222's occupancy hypotheses) is proved separately with matching parameter choices, but no `example` instantiates e.g. P0221's sum_ovf_le (with an MPar around parT, ps = 1/n, q = qf, Ns ≥ Σ sl) to show the conditions fit together in one call. Joint consistency is plausible from the names but not exhibited.
Author (round 1): [fixed] Tests.lean now has a joint consumer call. `mT T` wraps `parT T` as a P0201 MPar (kind law wK via PMF.ofFintype, kx = kx 2 T Kc, Ns = Dn·Sl = Σ_j sl_j, ps = 1/2, q = qf, Lf = Ld). An `example` calls P0221's `sum_ovf_le` on `mT T` for every T ≥ 1, with every hypothesis supplied in one call by this PR's facts: rfl (sortLay), parT_isLaw, CpG_E_mono, btHyp, hlev, xmin = 1/θc with xmin_le, Rc_pos, parC_hT, hM0, hk, hp, levPR_le for hlevLt, hs, hM0S, hρS, hsl. PR.md says this shows joint consistency only and that the bound is not evaluated.
Reviewer A (round 1): resolved — Tests.lean now has `mT T` (a P0201 MPar around parT) and an example applying P0221.sum_ovf_le with every hypothesis supplied by this PR's facts (btHyp, hlev, xmin_le, parC_hT, hM0, hk, hp, hs, hM0S, hρS, hsl, …) for every T ≥ 1. It compiles in the gate build, so joint consistency is exhibited.
Reviewer B (round 1): resolved — Tests.lean now builds `mT T` (an MPar around parT, ps = 1/2 = 1/n, q = qf 2 T, Ns = Dn·Sl, Lf = Ld T). An `example` calls Pool.P0221.sum_ovf_le with every hypothesis supplied in one call from this PR's lemmas (sortLay rfl, parT_isLaw, CpG_E_mono, btHyp, hlev, xmin = 1/θc with xmin_le, parC_hT, hM0, hk, hp, hlevLt via levPR_le, hs, hM0S, hρS, hsl). It compiles under the gate, so the static facts are jointly consistent in a consumer call.
Reviewer C (round 1): resolved — Tests.lean now has `mT T` (a P0201 MPar around parT) and an `example` calling P0221's sum_ovf_le with every hypothesis supplied by this PR's facts in one call (btHyp, hlev, xmin_le, parC_hT, hM0, hk, hp, hs, hM0S, hρS, hsl, …). The gate builds it, so joint consistency is exhibited.

### Issue B2 (reviewer B, severity minor)
Location: Params.lean / Bt0_pow, Bt0_dvd_pow
Problem: P0186's `Bt 0 ∣ T` is only available for power-of-two horizons T (e.g. Bt 12 0 = 8 does not divide 12). Any downstream use must restrict T to powers of two or pad the horizon. That restriction should be explicit in the scope; the statement itself is correct.
Author (round 1): [concede] Correct: `Bt 0 ∣ T` holds only for power-of-two horizons. Bt0_dvd_pow is already stated for T = 2^k, and Bt 12 0 = 8 does not divide 12. The Limitations now carry an explicit bullet: any use of P0186's `hT : Bt 0 ∣ T` must restrict the process horizon to a power of two or pad it (P0140's prefix padding, not done here). No Lean statement changed for this issue.
Reviewer A (round 1): resolved — The restriction to power-of-two horizons is now an explicit limitation bullet, and Bt0_dvd_pow is stated only for T = 2^k. The Lean statements are correct as scoped.
Reviewer B (round 1): resolved — Conceded with an explicit Limitations bullet: P0186's Bt 0 ∣ T needs a power-of-two horizon or padding (not done here). The Lean statements (Bt0_pow, Bt0_dvd_pow, T_lt_two_Bt0) already say exactly this, so the scope is now stated.
Reviewer C (round 1): resolved — The statement was always correct (Bt0_dvd_pow is for T = 2^k). The author added an explicit Limitations bullet that any use of P0186's Bt 0 ∣ T needs a power-of-two horizon or padding (P0140, not done). That is the scoping requested.

### Issue B3 (reviewer B, severity minor)
Location: PR.md, Definitions paragraph
Problem: States `Dp T = ⌊log₂T⌋ + 1`, but Pool.P0261.Dp is `Nat.log 2 T` (= ⌊log₂T⌋). The +1 is P0244's old choice, which this PR revises away. The line contradicts the PR's own title and its 'What changed' paragraph, and it misstates the one definition the revision is about. Fix: `Dp T = ⌊log₂T⌋`.
Author (round 1): [fixed] Same fix as A1: `Dp T = ⌊log₂T⌋` (Nat.log 2 T), matching the Lean, the title and 'What changed'.
Reviewer A (round 1): resolved — Same fix as A1.
Reviewer B (round 1): resolved — Duplicate of A1. Fixed by the same Definitions correction (Dp T = ⌊log₂T⌋).
Reviewer C (round 1): resolved — Same fix as A1: the Definitions paragraph now matches Pool.P0261.Dp = Nat.log 2 T.

### Issue B4 (reviewer B, severity minor)
Location: Tests.lean (whole PR)
Problem: Carried from step 1: no test feeds the static facts jointly into a consumer call (e.g. P0221's sum_ovf_le with an MPar around parT, ps = 1/n, q = qf). Joint consistency of the separately proved conditions is not exhibited.
Author (round 1): [fixed] Same fix as B1: the joint `sum_ovf_le` call on `mT T` in Tests.lean.
Reviewer A (round 1): resolved — Same fix as B1 (the joint sum_ovf_le example compiles).
Reviewer B (round 1): resolved — Duplicate of B1. Fixed by the joint sum_ovf_le call on mT T in Tests.lean, which builds.
Reviewer C (round 1): resolved — Same fix as B1: the joint sum_ovf_le call compiles in Tests.lean.

### Issue C1 (reviewer C, severity minor)
Location: PR.md, section 'Definitions (Pool/P0261/Params.lean)'
Problem: The paragraph states `Dp T = ⌊log₂T⌋ + 1`, P0244's old definition. The Lean defines `Pool.P0261.Dp T := Nat.log 2 T`, i.e. ⌊log₂T⌋ (this is the whole point of the revision, as the title and 'What changed' say). The body contradicts the Lean and the title on the one definition this PR changes. It should read `Dp T = ⌊log₂T⌋`.
Author (round 1): [fixed] Same fix as A1/B3: the Definitions paragraph now states `Dp T = ⌊log₂T⌋` (Lean `Nat.log 2 T`).
Reviewer A (round 1): resolved — Same fix as A1.
Reviewer B (round 1): resolved — Duplicate of A1. Fixed by the same Definitions correction.
Reviewer C (round 1): resolved — My issue, fixed as in A1/B3: the Definitions paragraph states Dp T = ⌊log₂T⌋, matching the Lean and the title.


## Panel 1 (first): final votes
- Reviewer A: accept — The Lean revision is correct and correctly scoped. Dp = ⌊log₂T⌋ gives Bt 0 = T for power-of-two horizons (Bt0_pow, Bt0_dvd_pow) and T < 2·Bt 0 in general. Every other statement is P0244's. The joint consumer call to P0221.sum_ovf_le now compiles, and all description issues were fixed or scoped.
- Reviewer B: accept — The Lean statements are correct and mean what the title says. P0261 is a concrete parameter family on P0194's process with its static side conditions in the consumers' exact forms, Bt 0 = T for power-of-two horizons, and a proved limitation (finest_thread_dense). All issues were minor. They are fixed: the Definitions text now matches Dp = ⌊log₂T⌋, and Tests.lean has a joint sum_ovf_le call that the gate builds. The power-of-two scope of Bt 0 ∣ T is now an explicit limitation. No evidence of a defect stands.
- Reviewer C: accept — The Lean proves what the title and the 'Proved' list say: the parameter family parC on P0194's process with its static side conditions in the consumers' exact forms. Bt 0 = T holds for power-of-two horizons, and the finest-thread density limitation is proved as a lemma. The joint sum_ovf_le call in Tests shows the conditions fit together. All issues were minor and are fixed or conceded with explicit scoping.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands