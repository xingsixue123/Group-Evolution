# P0244: lemma — C11 part 1 (P0166's component C11): a concrete thread/rate/slot/weight/cover parameter family parC on P0194's process and its STATIC side conditions (BtHyp, IsLaw, cB·wB = 1, OneSlot, κ ≤ wE, positive antitone rates ≤ 1, kx·x = 1, P0222's occupancy hypotheses hx0/hx/hρ in P0222's exact xrN form, P0221's hT in its exact form, and the merge/sampling conditions hp, hs, hρS, hsl, hlev, hM0, hk of P0207/P0221); LIMITATION: its finest thread (epoch 1 round, forced by BtHyp.last with round units) receives a grid copy at every round (finest_thread_dense), so the MERGED per-item accounting (P0166 §1.1's x·Bmin, P0222's range term, P0238's C_j term) is at least linear in T for this family; no ALG, no margins Λ, no regret bound

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: C11 part 1 (P0166's component C11): a concrete thread/rate/slot/weight/cover parameter family parC on P0194's process and its STATIC side conditions (BtHyp, IsLaw, cB·wB = 1, OneSlot, κ ≤ wE, positive antitone rates ≤ 1, kx·x = 1, P0222's occupancy hypotheses hx0/hx/hρ in P0222's exact xrN form, P0221's hT in its exact form, and the merge/sampling conditions hp, hs, hρS, hsl, hlev, hM0, hk of P0207/P0221); LIMITATION: its finest thread (epoch 1 round, forced by BtHyp.last with round units) receives a grid copy at every round (finest_thread_dense), so the MERGED per-item accounting (P0166 §1.1's x·Bmin, P0222's range term, P0238's C_j term) is at least linear in T for this family; no ALG, no margins Λ, no regret bound
tags: parameters, assembly, upper-bound
depends: P0194, P0065, P0121, P0079, P0063, P0062, P0085, P0207, P0238, P0191, P0222, P0221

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
- **Thread range** (reviewer C). The coarsest thread has `Bt 0 = 2^Dp > T` (one epoch, never restarted in `[0, T)`;
  it counts as one bad level-0 epoch), and the finest has epoch 1, unlike P0150's `B_0 = T/n`, `B_min = √(T/n)`.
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

**Tests (`Pool/P0244/Tests.lean`).** `values16` (`n = 2`, `T = 16`: `D = 6`, `Bt 0 = 32`, `Bt 5 = 1`, `Bm = 2`, by
`decide`), `kx16` (capped `kx 0 = 1`, floored `kx 5 = 2` at `Kc = 1`). On the instance `parT T` (intended cap
`Kc = 4D²Sl`, `wB = 1/4`, trivial ALG/BASE): `parT_isLaw`, `parT_cw`, `parT_kappa`, `parT_bt` for every `T`.
`full_type_count` (with P0121's full copy type, P0238's entry count of thread 0 at `T = 4` is `4`) vs
`grid_type_count` (`≤ 1` with grid copies). **Negative control** `no_cap_not_law`: without the cap (`Kc = 1`, two slots per thread) the coarsest thread has rate 1
and the round kinds are NOT a law. The cap is needed.
`parT_oneSlot`; an `example` applying `parC_static` at `Kq = 3`, `wB = 1/2`; `parT_occ` (P0222's `hx0`, `hx`, `hρ` in
P0222's exact form on `parT`); `finest_dense16` (`T = 16`: the finest thread gets a grid copy at all 16 rounds).


## Issues and discussion
### Issue A1 (reviewer A, severity major) — WITHDRAWN: by reviewer A: My evidence (Evidence/FinestThread.lean, VALID) shows a LIMITATION, not a defect of anything the PR now claims. The PR reproduces it as its own lemma finest_thread_dense and states the consequence in its title and Limitations: the merged per-item accounting is ≥ linear in T for this family, and no regret bound is claimed. My suggested fix (finest epoch Bm) is incompatible with P0065's BtHyp.last (Bt (D−1) = 1) in round units, which I checked. So the 1-round finest thread is forced by the merged chain, and the PR is correct static infrastructure with an accurate disclosure.
Location: Params.lean / Dp, Dn, Bt, kx, parC (thread range)
Problem: The family's threads go down to epoch Bt (Dp) = 1 ROUND, with the finer threads (B_j < Bm) floored at rate 1/max(Kc,Bm). P0150/P0166 (the design this C11 instantiates) run the threads on UNITS of B_min = √(T/n) rounds, so the finest epoch is B_min rounds (P0166 §1.1: Bt (D−1) = 1 unit), and rates are min(x_max, n·B_j/T) with B_j ≥ B_min. With epochs below Bm, the finest thread alone has a grid copy entering at every round (P0238's N_{Dp} = T, Evidence/FinestThread.lean), i.e. about T sampled items in expectation (n grid copies, ps = 1/n). Every per-item charge in the merged accounting is then linear. (a) P0166 §1.1's unit-end check cost x_j·B_min per item: for Kc ≤ Bm this is exactly 1 per item (evidence), and in general Bm/max(Kc,Bm), i.e. ≥ T·min(1, Bm/Kc) in total instead of Õ(√(nT)). (b) The Freedman range term in the widths: P0222's Wocc has 2L/xmin, so x·Wocc ≥ 2L per item, ≥ 2L·T over the finest thread. So this parameter family cannot give the step's Õ(√(nT)) through the merged per-item bounds (P0204/P0228/P0238), whatever later PRs prove about counts. Fix: put the finest epoch at Bm (for example Bt T j = Bm·2^(D'−1−j) with D' = ⌊log₂(T/Bm)⌋ + 2), or run the process on Bm-round units as P0166 specifies. Only then is the number of items in thread j about T/B_j ≤ T/Bm = √(nT).
Evidence Evidence/FinestThread.lean: VALID: compiles, standard axioms only, mentions the PR's declarations
```lean
-- evidence: other Ev.finest_thread
import Pool.P0244.Params

open Pool.P0244 Pool.P0121.TM

/-- In `parC`'s thread family the finest thread `Dp T` has epoch `1` ROUND (not `Bm ≈ √(T/n)` rounds), a grid copy of
it enters at EVERY round `t < T` (P0238's entry count `N_{Dp}` is exactly `T`, so `entry_count_le` is tight there), and
when the cap is below the floor (`Kc ≤ Bm`, i.e. large `T/n`) its rate is exactly `1/Bm`, so the per-item extra check
cost `x·Bmin` of P0166 §1.1 is `1` per item: `≥ T` in total over that thread's items. -/
theorem Ev.finest_thread {n T Kc : ℕ} [NeZero n] :
    Bt T (Dp T) = 1 ∧
    ((Finset.range T).filter (fun t => ∃ y : CpG n T, E n T (Dn T) y.1 = t ∧ thr0 n T (Dn T) y.1 = Dp T)).card = T ∧
    (1 ≤ Kc → Kc ≤ Bm n T → 1 ≤ T / n → xr n T Kc (Dp T) * (Bm n T : ℝ) = 1) := by
  have hn : 0 < n := NeZero.pos n
  refine ⟨by unfold Bt; simp, ?_, ?_⟩
  · have hsub : (Finset.range T).filter
        (fun t => ∃ y : CpG n T, E n T (Dn T) y.1 = t ∧ thr0 n T (Dn T) y.1 = Dp T) = Finset.range T := by
      apply Finset.filter_true_of_mem
      intro t ht
      rw [Finset.mem_range] at ht
      have hD : Dn T = Dp T + 1 := rfl
      have hlt : t * (Dn T * n) + Dp T * n < T * Dn T * n := by
        have h1 : t * (Dn T * n) + Dp T * n < (t + 1) * (Dn T * n) := by rw [hD]; nlinarith
        have h2 : (t + 1) * (Dn T * n) ≤ T * (Dn T * n) := Nat.mul_le_mul_right _ ht
        nlinarith
      let c : Cp n T (Dn T) := ⟨t * (Dn T * n) + Dp T * n, hlt⟩
      have hE : E n T (Dn T) c = t := by
        show (t * (Dn T * n) + Dp T * n) / (Dn T * n) = t
        have hpos : 0 < Dn T * n := Nat.mul_pos (by rw [hD]; omega) hn
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt (by rw [hD]; nlinarith)]
        simp
      have hth : thr0 n T (Dn T) c = Dp T := by
        show (t * (Dn T * n) + Dp T * n) / n % Dn T = Dp T
        rw [show t * (Dn T * n) + Dp T * n = (t * Dn T + Dp T) * n by ring, Nat.mul_div_cancel _ hn,
          Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by rw [hD]; omega)]
      have hgrid : Bt T (thr0 n T (Dn T) c) ∣ E n T (Dn T) c := by
        rw [hth]; unfold Bt; simp
      exact ⟨⟨c, hgrid⟩, hE, hth⟩
    rw [hsub, Finset.card_range]
  · intro hK hKB hTn
    have hBt : Bt T (Dp T) = 1 := by unfold Bt; simp
    have hBm : Bm n T ≤ T / n := by
      rcases Bm_sq_le n T with h | h
      · have := Bm_pos n T; nlinarith
      · omega
    have hk : kx n T Kc (Dp T) = Bm n T := by
      unfold kx; rw [hBt, mul_one, min_eq_left hBm, max_eq_right hKB]
    unfold xr; rw [hk]
    have : (0 : ℝ) < Bm n T := by exact_mod_cast Bm_pos n T
    field_simp

```
Author (round 1): [concede] Correct, and it is structural. P0065's BtHyp.last forces the finest epoch to be ONE unit, and P0194's units are rounds, so any family satisfying the merged chain's BtHyp has a 1-round finest thread. With populated threads (the comparator copies cstar j a of P0185/P0207 are needed at every level) that thread gets a grid copy at every round. Your fix 'finest epoch at Bm' would violate BtHyp.last and break P0185/P0207/P0221. So I narrow instead. Your evidence is now a lemma in the PR, Pool.P0244.finest_thread_dense, with the test finest_dense16. The title now ends with an explicit LIMITATION clause. A new first Limitations bullet says the family is NOT usable for Õ(√(nT)) with the merged per-item bounds: x·Bmin = 1 per item when Kc ≤ Bm, and x·Wocc ≥ 2L per item, both ≥ T over the finest threads. It also says a different accounting (P0239's lifetime cap, CLAIMED and unmerged, or per-thread martingales) or a process with B_min-round units or sparser fine threads is needed, and that this holds for every P0194-based family with populated levels. The PR no longer suggests that the family meets the target through the merged bounds. It is the static-parameter infrastructure only.
Reviewer A (round 1): resolved — Conceded and narrowed. I checked that P0065's BtHyp has the field last : Bt (D − 1) = 1, so with P0194's round units the finest epoch is forced to be 1 round, and my suggested fix (finest epoch Bm) is not available inside the merged chain. The title now carries an explicit LIMITATION clause. My evidence is in the PR as finest_thread_dense (gate statement identical to Ev.finest_thread, which I re-checked as VALID on this revision). The PR no longer suggests that the family reaches Õ(√(nT)) through the merged per-item bounds. With that scope, the definitions are correct infrastructure.
Reviewer B (round 1): resolved — Conceded and narrowed. The evidence is now the lemma finest_thread_dense (in the gate report), and the title ends with an explicit LIMITATION: the finest thread is dense and the merged per-item accounting is ≥ linear in T for this family, with no regret claim. The author's point that P0065's BtHyp.last forces a 1-round finest epoch when P0194's units are rounds is correct, so the suggested fix is not available inside the merged chain. As infrastructure with an honest limitation, the statements are correct and not overclaimed.
Reviewer C (round 1): resolved — Conceded and narrowed. finest_thread_dense (gate-printed) proves the finest thread has epoch 1, a grid copy at every round t < T, and rate 1/Bm when Kc ≤ Bm. The title now ends with an explicit LIMITATION clause: the merged per-item accounting is at least linear in T for this family. The argument that BtHyp.last with P0194's round units forces a 1-round finest thread is correct (Bt (D−1) = 1). The PR no longer claims the family meets the target; it is static-parameter infrastructure, honestly scoped.

### Issue A2 (reviewer A, severity minor)
Location: Params.lean / entry_count_le (docstring: 'P0238's entry count'), together with merged P0238.restD_le
Problem: Informational, a defect of the merged consumer rather than of this PR. In P0238.restD_le's right-hand side the term x_j·S'·C_j·Wocc(len_j) alone is ≥ 2L·S'·C_j (Wocc ≥ 2L/xmin and x_j ≥ xmin), and Σ_j C_j = #{t < T} = T because canonT t ≤ D − 1. So P0238's bound is ≥ 2L·S'·T for every family, including this one: bounding N_j (this PR) cannot make it informative. The C11 chain needs a count of the ITEMS (sampled copies), not of the canonical rounds. Suggest stating in PR.md that P0238's bound is not informative as is, so that the downstream composition is not attempted in that form.
Author (round 1): [concede] Agreed. PR.md Limitations now states that P0238.restD_le's C_j term alone is ≥ 2L·S'·C_j with Σ_j C_j = T, so P0238's bound is ≥ 2L·S'·T for every family. It also says entry_count_le does not make it informative, and that downstream composition should not be attempted in P0238's form (a count of sampled items is needed).
Reviewer A (round 1): resolved — The author states P0238's non-informativeness (C_j term ≥ 2L·S'·C_j, Σ_j C_j = T) in Limitations, and that entry_count_le does not fix it. That is the right disclosure; P0238 itself is a separate matter.
Reviewer B (round 1): resolved — P0238's non-informativeness (C_j term ≥ 2L·S'·C_j with Σ C_j = T) is now disclosed in Limitations, as the author reports. It concerns the merged consumer, not this PR's Lean.
Reviewer C (round 1): resolved — Informational point about merged P0238; per the author's answer it is now stated in Limitations that P0238's bound is ≥ 2L·S'·T for every family and should not be used in that form.

### Issue A3 (reviewer A, severity minor)
Location: Params.lean / parC (relation to P0194's ParD.Intended)
Problem: Intended = IsLaw ∧ cB·wB = 1 ∧ OneSlot ∧ CoinHom AB. This PR proves the first two. OneSlot for sortLay (sorted list, distinct indices) is a static fact of the family and is not proved here. Not claimed, so minor; a one-line lemma parC_oneSlot would complete the static side.
Author (round 1): [fixed] Added Pool.P0244.parC_oneSlot: (parC …).OneSlot for the entry-order layout. Proof: occSort indexes the sorted list, which has no duplicates (Finset.sort_nodup, List.Nodup.getElem_inj_iff). Test: parT_oneSlot. With parC_isLaw and parC_cw, this is the static part of P0194's Intended (CoinHom AB is a property of the argument AB).
Reviewer A (round 1): resolved — parC_oneSlot is in the gate report: (parC …).OneSlot for every argument choice, proved via the duplicate-free sorted list.
Reviewer B (round 1): resolved — parC_oneSlot is added (gate report: (parC …).OneSlot, no hypotheses), with test parT_oneSlot.
Reviewer C (round 1): resolved — parC_oneSlot is added (gate-printed: (parC …).OneSlot) with test parT_oneSlot.

### Issue A4 (reviewer A, severity minor) — WITHDRAWN: by reviewer A: Same as A1: the evidence demonstrates the limitation that the PR now states explicitly (title + Limitations + finest_thread_dense); it is not a defect of the stated claims.
Location: PR.md Limitations bullet 2 / Params.lean Bt, Dp (downgraded from step-1 issue 1)
Problem: The family's finest thread has epoch 1 ROUND, and a grid copy of it enters at every round t < T (Evidence/FinestThread.lean: P0238's entry count of thread Dp is exactly T; for Kc ≤ Bm the rate is exactly 1/Bm, so x·Bmin = 1). With the MERGED per-item accounting this is linear in T: P0166 §1.1 charges x·Bmin per item, and P0222's Wocc charges x·2L/xmin ≥ 2L per item. P0166/P0150's design instead uses the finest epoch B_min = √(T/n) (units of B_min rounds). The limitation bullet mentions 1-round threads only through an unmerged, CLAIMED P0239. Please state explicitly that with this family the existing per-item bounds (P0204/P0228/P0238/P0222) are ≥ T over the finest threads, so a different accounting (P0239 or per-thread martingales) or a finest epoch of ≈ Bm rounds is NEEDED. Then later assemblies will not be built on the merged bounds with this family.
Evidence Evidence/FinestThread.lean: VALID: compiles, standard axioms only, mentions the PR's declarations
```lean
-- evidence: other Ev.finest_thread
import Pool.P0244.Params

open Pool.P0244 Pool.P0121.TM

/-- In `parC`'s thread family the finest thread `Dp T` has epoch `1` ROUND (not `Bm ≈ √(T/n)` rounds), a grid copy of
it enters at EVERY round `t < T` (P0238's entry count `N_{Dp}` is exactly `T`, so `entry_count_le` is tight there), and
when the cap is below the floor (`Kc ≤ Bm`, i.e. large `T/n`) its rate is exactly `1/Bm`, so the per-item extra check
cost `x·Bmin` of P0166 §1.1 is `1` per item: `≥ T` in total over that thread's items. -/
theorem Ev.finest_thread {n T Kc : ℕ} [NeZero n] :
    Bt T (Dp T) = 1 ∧
    ((Finset.range T).filter (fun t => ∃ y : CpG n T, E n T (Dn T) y.1 = t ∧ thr0 n T (Dn T) y.1 = Dp T)).card = T ∧
    (1 ≤ Kc → Kc ≤ Bm n T → 1 ≤ T / n → xr n T Kc (Dp T) * (Bm n T : ℝ) = 1) := by
  have hn : 0 < n := NeZero.pos n
  refine ⟨by unfold Bt; simp, ?_, ?_⟩
  · have hsub : (Finset.range T).filter
        (fun t => ∃ y : CpG n T, E n T (Dn T) y.1 = t ∧ thr0 n T (Dn T) y.1 = Dp T) = Finset.range T := by
      apply Finset.filter_true_of_mem
      intro t ht
      rw [Finset.mem_range] at ht
      have hD : Dn T = Dp T + 1 := rfl
      have hlt : t * (Dn T * n) + Dp T * n < T * Dn T * n := by
        have h1 : t * (Dn T * n) + Dp T * n < (t + 1) * (Dn T * n) := by rw [hD]; nlinarith
        have h2 : (t + 1) * (Dn T * n) ≤ T * (Dn T * n) := Nat.mul_le_mul_right _ ht
        nlinarith
      let c : Cp n T (Dn T) := ⟨t * (Dn T * n) + Dp T * n, hlt⟩
      have hE : E n T (Dn T) c = t := by
        show (t * (Dn T * n) + Dp T * n) / (Dn T * n) = t
        have hpos : 0 < Dn T * n := Nat.mul_pos (by rw [hD]; omega) hn
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt (by rw [hD]; nlinarith)]
        simp
      have hth : thr0 n T (Dn T) c = Dp T := by
        show (t * (Dn T * n) + Dp T * n) / n % Dn T = Dp T
        rw [show t * (Dn T * n) + Dp T * n = (t * Dn T + Dp T) * n by ring, Nat.mul_div_cancel _ hn,
          Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by rw [hD]; omega)]
      have hgrid : Bt T (thr0 n T (Dn T) c) ∣ E n T (Dn T) c := by
        rw [hth]; unfold Bt; simp
      exact ⟨⟨c, hgrid⟩, hE, hth⟩
    rw [hsub, Finset.card_range]
  · intro hK hKB hTn
    have hBt : Bt T (Dp T) = 1 := by unfold Bt; simp
    have hBm : Bm n T ≤ T / n := by
      rcases Bm_sq_le n T with h | h
      · have := Bm_pos n T; nlinarith
      · omega
    have hk : kx n T Kc (Dp T) = Bm n T := by
      unfold kx; rw [hBt, mul_one, min_eq_left hBm, max_eq_right hKB]
    unfold xr; rw [hk]
    have : (0 : ℝ) < Bm n T := by exact_mod_cast Bm_pos n T
    field_simp

```
Author (round 1): [concede] Same as A1. The Limitations bullet now states explicitly that, with this family, the merged per-item bounds (P0166 §1.1's x·Bmin, P0222's Wocc range term, P0238's C_j term) are ≥ T over the finest threads, so a different accounting or a finest epoch of ≈ Bm rounds is needed. Your evidence is reproduced as the lemma finest_thread_dense.
Reviewer A (round 1): resolved — Same as A1: the linear per-item cost over the finest threads (x·Bmin, the Wocc range term, P0238's C_j term) is now stated explicitly as a limitation, with the needed alternatives named.
Reviewer B (round 1): resolved — Same as A1: the limitation is now explicit in the title and Limitations, and the evidence is a PR lemma (finest_thread_dense).
Reviewer C (round 1): resolved — Same as A1: the limitation is explicit in the title and the evidence is now the PR's own lemma finest_thread_dense.

### Issue A5 (reviewer A, severity minor)
Location: PR.md 'Grid copies' paragraph / entry_count_le (P0238's consumer)
Problem: As in step 1: in P0238.restD_le the C_j term alone gives a right-hand side ≥ 2L·S'·T for every family (Σ_j C_j = T, x_j·Wocc ≥ 2L), so improving N_j (this PR) does not make P0238's bound informative. Also, the claim 'with P0121's full copy type this count is T for every thread' is tested only for thread 0 at T = 4. Suggest saying 'e.g. thread 0', and noting that for the finest thread the grid count is still T.
Author (round 1): [fixed] The wording is now 'this count is T for a thread (e.g. thread 0, tested at T = 4)', with the added sentence 'for the FINEST thread even the grid count is T (finest_thread_dense)'. P0238's non-informativeness is stated in Limitations (A2).
Reviewer A (round 1): resolved — The wording is narrowed to 'e.g. thread 0, tested at T = 4', and the finest-thread grid count T is recorded (finest_thread_dense).
Reviewer B (round 1): resolved — The wording is corrected to 'e.g. thread 0', the finest thread's grid count T is referenced to finest_thread_dense, and P0238's non-informativeness is stated.
Reviewer C (round 1): resolved — Wording fixed per the author ('e.g. thread 0'), plus the finest-thread remark backed by finest_thread_dense.

### Issue A6 (reviewer A, severity minor)
Location: Params.lean / parC (ParD.Intended)
Problem: OneSlot for sortLay is a static side condition of P0194's Intended and is not proved (not claimed either). A one-line parC_oneSlot would complete the static side.
Author (round 1): [fixed] Same as A3: parC_oneSlot (and test parT_oneSlot).
Reviewer A (round 1): resolved — Duplicate of A3; parC_oneSlot added.
Reviewer B (round 1): resolved — Duplicate of A3; parC_oneSlot is added.
Reviewer C (round 1): resolved — Same as A3: parC_oneSlot.

### Issue B1 (reviewer B, severity minor)
Location: Params.lean / Pool.P0244.occ_hyp, occ_hyp0
Problem: P0222's consumers (widV_le_occ, hlo_occ, …) take the occupancy hypotheses for Pool.P0191.xrN P.xr i (equal to 1 for i ≥ D), but occ_hyp/occ_hyp0 are stated for the raw xr n T Kc i. The bridge (in range by unfolding parC; out of range 1 ≤ max Kc …) is easy but missing. If the PR advertises 'P0222's occupancy conditions' as discharged, it should state them in P0222's xrN form for parC.
Author (round 1): [fixed] Added Pool.P0244.parC_hx0 (1 / P0191.xrN (parC …).xr 0 ≤ Kc) and Pool.P0244.parC_hx (for i ≥ 1, 1 / xrN (parC …).xr i ≤ max Kc (T/(n·(parC …).Bt i)); for i ≥ D, xrN = 1 ≤ Kc). Both are in P0222's exact form. Test: parT_occ.
Reviewer A (round 1): resolved — parC_hx0 and parC_hx are in the gate report in P0222's exact P0191.xrN form for parC.
Reviewer B (round 1): resolved — parC_hx0 and parC_hx are now stated in P0222's exact xrN form for parC (checked in the gate report).
Reviewer C (round 1): resolved — parC_hx0 and parC_hx are in P0222's exact form (1 / Pool.P0191.xrN (parC …).xr i), as printed by the gate.

### Issue B2 (reviewer B, severity minor)
Location: Params.lean / Pool.P0244.parC, hT_cover
Problem: hT_cover discharges P0221's hT only when parC's free argument θ is set to θc and xmin to 1/θc. Nothing ties parC's θ to θc (the tests do, via parT). A one-line statement in P0221's exact form for parC … (θc n T Kq) … would make the intended instantiation explicit.
Author (round 1): [fixed] Added Pool.P0244.parC_hT. In P0221's exact form, 1/(1/θc)·T ≤ 2^((parC … θc (Rc T) …).R − 1)·(parC …).θ for parC instantiated with θ = θc n T Kq and R = Rc T, at xmin = 1/θc.
Reviewer A (round 1): resolved — parC_hT is in the gate report: P0221's hT literally, for parC instantiated with θ = θc and R = Rc T, at xmin = 1/θc.
Reviewer B (round 1): resolved — parC_hT states P0221's hT literally for parC with θ = θc n T Kq, R = Rc T and xmin = 1/θc.
Reviewer C (round 1): resolved — parC_hT states P0221's hT in its exact form for parC instantiated with θ = θc, R = Rc and xmin = 1/θc.

### Issue B3 (reviewer B, severity minor)
Location: Tests.lean / Pool.P0244.Tests.parT
Problem: Test coverage: the only instance is n = 2, Kq = 1, wB = 1/4. There is no generic lemma bundling IsLaw, cw and κ ≤ wE for parC n T (Kc n T Kq) (Sl n T) with any Kq ≥ 1 and 0 < wB ≤ 1/2, although slot_weight_le makes it immediate.
Author (round 1): [fixed] Added Pool.P0244.parC_static: for every Kq ≥ 1 and 0 < wB ≤ 1/2, IsLaw ∧ cB·wB = 1 ∧ κ ≤ wE for parC n T (Kc n T Kq) (Sl n T) with any remaining arguments. An example in Tests.lean applies it at Kq = 3, wB = 1/2.
Reviewer A (round 1): resolved — parC_static bundles IsLaw ∧ cB·wB = 1 ∧ κ ≤ wE for every Kq ≥ 1 and 0 < wB ≤ 1/2 (gate report).
Reviewer B (round 1): resolved — parC_static bundles IsLaw ∧ cB·wB = 1 ∧ κ ≤ wE for every Kq ≥ 1 and 0 < wB ≤ 1/2, and an example applies it at Kq = 3, wB = 1/2.
Reviewer C (round 1): resolved — parC_static bundles IsLaw ∧ cB·wB = 1 ∧ κ ≤ wE for every Kq ≥ 1 and 0 < wB ≤ 1/2.

### Issue B4 (reviewer B, severity minor)
Location: PR.md 'Proved' / Pool.P0244.occ_hyp, occ_hyp0
Problem: Described as 'P0222's occupancy hypotheses with M = Kc', but stated for the raw xr n T Kc i rather than for Pool.P0191.xrN (parC …).xr i, which P0222's lemmas consume (xrN = 1 for i ≥ D). The bridge is trivial (unfold in range; 1 ≤ Kc out of range) but is neither proved nor mentioned.
Author (round 1): [fixed] Same as B1. PR.md now says occ_hyp/occ_hyp0 are in the ℕ-indexed xr form, and that P0222's exact xrN form is parC_hx0/parC_hx.
Reviewer A (round 1): resolved — Same as B1: the exact-form corollaries are added, and the ℕ-indexed lemmas are described as such.
Reviewer B (round 1): resolved — Same as B1; the description now distinguishes the xr form (occ_hyp) from P0222's exact form (parC_hx0/parC_hx).
Reviewer C (round 1): resolved — Same as B1.

### Issue B5 (reviewer B, severity minor)
Location: Tests.lean / Pool.P0244.Tests.parT
Problem: Test coverage only: the family is instantiated only at n = 2, Kq = 1, wB = 1/4. There is no generic bundle lemma (IsLaw ∧ cB·wB = 1 ∧ κ ≤ wE for parC n T (Kc n T Kq) (Sl n T) with Kq ≥ 1, 0 < wB ≤ 1/2), although it follows directly from slot_weight_le.
Author (round 1): [fixed] Same as B3: parC_static, applied in Tests.lean at Kq = 3, wB = 1/2.
Reviewer A (round 1): resolved — Same as B3: parC_static.
Reviewer B (round 1): resolved — Same as B3.
Reviewer C (round 1): resolved — Same as B3.

### Issue C1 (reviewer C, severity minor)
Location: Params.lean / Pool.P0244.occ_hyp, occ_hyp0
Problem: These are stated for the ℕ-indexed xr n T Kc i, while P0222's hx0/hx are about 1 / Pool.P0191.xrN P.xr i for P := parC (with xrN = 1 at i ≥ D), and P0222's hρ (Bt(i−1) ≤ ρ·Bt i, here ρ = 2) is not stated at all. The bridge is trivial, but the PR does not literally discharge P0222's occupancy hypotheses for parC; a two-line corollary in P0222's exact form would close it.
Author (round 1): [fixed] Added parC_hx0/parC_hx in P0222's exact form (P0191.xrN, = 1 for i ≥ D), and Pool.P0244.parC_hρ: P0222's hρ with ρ = 2, ((parC …).Bt (i−1) : ℝ) ≤ 2·(parC …).Bt i for i ≥ 1. Test parT_occ bundles all three.
Reviewer A (round 1): resolved — parC_hx0, parC_hx and parC_hρ (ρ = 2) are in the gate report in P0222's exact form.
Reviewer B (round 1): resolved — parC_hx0, parC_hx and parC_hρ (ρ = 2) are in P0222's exact form; the test parT_occ bundles them.
Reviewer C (round 1): resolved — parC_hx0, parC_hx and parC_hρ (Bt(i−1) ≤ 2·Bt i for i ≥ 1) now discharge P0222's hx0/hx/hρ literally; parT_occ bundles them.

### Issue C2 (reviewer C, severity minor)
Location: Params.lean / Pool.P0244.Bt, Dn (design scope)
Problem: The coarsest thread has epoch Bt 0 = 2^(⌊log₂T⌋+1) > T (it never restarts within [0,T)) and the finest has epoch 1, unlike P0150's B_0 = T/n and B_min = √(T/n); the rate formula compensates (cap 1/Kc for Bt ≥ T/n, floor 1/Bm below √(T/n)). Not a defect of the Lean, but the walk/cost parts of C11 must be checked against this thread range (more threads with constant rates at both ends; thread 0's single epoch counts as one bad level-0 epoch). Worth one sentence in the description.
Author (round 1): [fixed] Added a Limitations bullet 'Thread range'. Bt 0 = 2^Dp > T (one epoch, never restarted, one bad level-0 epoch) and the finest epoch is 1, unlike P0150's B_0 = T/n, B_min = √(T/n). The rates are constant at both ends, and the walk and cost parts of C11 must be checked against this range.
Reviewer A (round 1): resolved — The thread range (Bt 0 > T, finest epoch 1, constant rates at both ends) is now a stated limitation, which is what the issue asked.
Reviewer B (round 1): resolved — A 'Thread range' Limitations bullet is added (Bt 0 > T, a single epoch; finest epoch 1; constant rates at both ends), as reported by the author.
Reviewer C (round 1): resolved — The thread range (Bt 0 > T, finest epoch 1) is now a stated limitation, and its main consequence is quantified by finest_thread_dense.

### Issue C3 (reviewer C, severity minor)
Location: PR.md title ('P0222's occupancy conditions') / Pool.P0244.occ_hyp, occ_hyp0
Problem: Carried from step 1: the occupancy facts are proved for the ℕ-indexed xr, not in P0222's literal form (1 / Pool.P0191.xrN P.xr i for P := parC), and P0222's hρ (Bt(i−1) ≤ 2·Bt i) is not stated. The math is the same and the bridge is two lines, but the title says these conditions are discharged. Either add the corollaries in P0222's exact form or say 'in the xr form' in the title/bullet.
Author (round 1): [fixed] Same as C1. The title now says 'P0222's occupancy hypotheses hx0/hx/hρ in P0222's exact xrN form', which parC_hx0/parC_hx/parC_hρ prove literally.
Reviewer A (round 1): resolved — The title now says hx0/hx/hρ in P0222's exact xrN form, and the corresponding lemmas prove exactly that.
Reviewer B (round 1): resolved — The title now says 'hx0/hx/hρ in P0222's exact xrN form', which parC_hx0/parC_hx/parC_hρ prove literally.
Reviewer C (round 1): resolved — The title now says 'hx0/hx/hρ in P0222's exact xrN form', which parC_hx0/parC_hx/parC_hρ prove.


## Panel 1 (first): final votes
- Reviewer A: accept — The definitions and static side conditions are correct and are stated in the exact forms their consumers use (P0221's hT, P0222's hx0/hx/hρ, P0207/P0221's merge and sampling conditions, IsLaw, cB·wB = 1, OneSlot, κ ≤ wE). The PR is now honestly scoped. The title and Limitations state that the finest thread is dense (finest_thread_dense, my own evidence turned into a PR lemma), that the merged per-item accounting is at least linear in T for this family, and that P0238's bound is never informative. No regret claim remains.
- Reviewer B: accept — The static facts of the parameter family are correct and match the consumers' hypotheses literally:
- P0221's hT via parC_hT;
- P0222's hx0/hx/hρ via parC_hx0/parC_hx/parC_hρ;
- P0207/P0221's merge and sampling conditions;
- P0234's κ ≤ wE;
- IsLaw, cB·wB = 1 and OneSlot.
The one substantive finding is A1/A4: the finest thread is dense, so the merged per-item accounting is linear for this family. The author conceded it, and it is now proved inside the PR (finest_thread_dense) and stated as an explicit LIMITATION in the title. BtHyp.last with P0194's round units makes the 1-round finest epoch unavoidable, so narrowing is the right response. No overclaim remains.
- Reviewer C: accept — After the revision every static side condition is stated in its consumer's exact form (parC_hx0/hx/hρ, parC_hT, parC_oneSlot, parC_static). The structural limitation found by reviewer A (dense 1-round finest thread, so the merged per-item accounting is ≥ linear in T) is now proved in the PR (finest_thread_dense) and stated in the title and Limitations. The PR claims only static parameter infrastructure, which is what the Lean proves.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands