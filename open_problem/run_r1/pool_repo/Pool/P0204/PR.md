type: lemma
title: Probing term of P0181's round-level process IN EXPECTATION over the round coins (P0166's C9, probing part), for fixed sampling/filter bits, with Lw = 1, qB·cB = 1, margins ≤ Λb and horizon-scale widths: E[Σ_{t<T} Σ_y probeVal] ≤ (Λb + W + Bmin)·#{sampled copies entering before T} + S·T·(|ι|(T+1)e^{−L} + P(some start-pool member set before T does not fit the layout)), W = widV(T(S+cB), 1+cB, L); discharges P0196's placement, interval and concentration hypotheses; the fit probability and the conversion to P0187's per-round form are NOT done
tags: concentration, probing, upper-bound
depends: P0196, P0198, P0187, P0189, P0158, P0181, P0083, P0111

**What this is.** P0196 bounds P0181's probing sum pathwise under three hypotheses: one slot per active member
(`hplace`), active intervals (`hint`, discharged by P0198) and concentration at the (b″) checks (`hconc`). This PR
discharges them and takes the expectation over P0181's i.i.d. round coins (law `Pool.P0187.nu`, sampling bits `ωs`
and filter bits `φ` fixed).

**Limitations, stated first.**
1. Only for **fixed** `ωs`, `φ`. The count `#{x | ωs x ∧ E x < T}` is pathwise in `ωs`; its expectation under a
   sampling law is not taken here.
2. The fit probability `P(¬Fit)` is a term of the bound, **not bounded here**. `Fit T ω` says that at every round
   `< T` the layout `P.occ` places the start-pool members (`Places`, below). For the capped entry-order layout this
   holds when the members fit (`places_capSort`), so `P(¬Fit) ≤ P(some member set before T has more than S'
   elements)`, which is a pool-size statement (P0109/P0156/P0170 type). That step is not made here.
3. **Parameters.** Data weights `Lw = 1` (the pool's increment `S·ℓ` is then unbiased for `ℓ`). BASE's factor `cB`
   satisfies `qB·cB = 1` (B̂ unbiased). Margins satisfy `Λ x c ≤ Λb` for all `x, c` (uniform; P0196 allows
   age-local margins, this PR does not use them).
4. **Widths are horizon-scale.** `W = Wd P L T = widV(T(S+cB), 1+cB, L) = 2√(T(S+cB)L) + 2(1+cB)L`. The good event
   `Good` has the member's own lifetime-scale width `widV((m−E x)(S+cB), …)`. `conc_of_good` weakens it to `W` because
   P0196's `probe_total_le_count` takes one `W`. A per-member version through P0196's `probe_total_le` (which takes
   per-member Γ x) would give Σ_x √(D_x·S) instead of #·√(T·S); not done.
5. The bound is for `E_T[Σ_{t<T} Σ_y probeVal]`. P0187's identity has `(1/S)·Σ_t E_{coins<t}[Σ_y probeVal_t]`. The
   two are equal by horizon marginalization (probeVal at t reads coins < t), but that conversion is not proved here.

**Main results.**
- `Pool.P0204.probe_expect_le`: the bound in the title. Hypotheses: `0 < S`, `0 < N`, `0 < D`, `0 < Lv`,
  `lev + 1 < Lv`, `0 < Bmin`, `Lw = 1`, `qB·cB = 1`, `0 ≤ Λb`, `Λ ≤ Λb`, `L > 0`.
- `Pool.P0204.prob_not_good`: the good event `Good L T` fails with probability `≤ |ι|·(T+1)·e^{−L}`. This is a
  union over copies and horizons `m ≤ T` of P0158's `interval_tailV` (upper tail only) applied to the member
  increments.
- `Pool.P0204.incrV_Dx`: the centred member increments `Dx x` satisfy P0158's `IncrV`: range `1 + cB`, mean `0`,
  second moment `≤ S + cB`. `Dfull ω s x` is `trueG − (incX − incB)` on rounds where `x` is active and the layout
  places the members (`Ok`), and `0` elsewhere. Here `trueG` is ℓ_s(arm x) − bPol_s, `incX` is the pool's data
  increment (`S·Lz` when the drawn position holds `x`), and `incB` is B̂'s increment. The mean-zero step uses `Places`
  (exactly one position holds `x`, so `E[incX] = Lz`) and `qB·cB = 1` (so `E[incB] = bPol`). The second-moment step
  uses that a slot position is never a BASE position, so `incX·incB = 0`.
- `Pool.P0204.conc_of_good` (**discharges P0196's `hconc`**): on `Good` and `Fit`, for x active on [E x, m) with
  `m < T`, Σ_{[E x, m)} (ℓ_t(arm x) − bPol_t) ≤ `Pool.P0196.estGap` + W.
- `Pool.P0204.estGap_eq` / `est_sum` / `Bh_sum`: while x is not retired, P0196's `estGap` equals
  Σ_{u∈[E x, m)} (incX − incB). This uses P0156's `gRun_succ_est` and `zInc_active`.
- `Pool.P0204.runSum_ext`, `runSum_gD_Dx`: run sums on coin prefixes equal path sums on P0187's extended path, for
  quantities reading only the coins up to their round.
- `Pool.P0204.nSlots_eq` (**discharges P0196's `hplace`**): if the layout places the start-pool members at round t,
  then `nSlots t x = 1` iff x is active, and `0` otherwise.
- `Pool.P0204.everActive_sub`: members ever active before T are sampled copies (`ωs x = true`) with `E x < T`. It
  uses P0083's `mem_tpools_sampled` and `mem_startPools_sampled`.
- `Pool.P0204.probe_total_le_sampled`: P0196's `probe_total_le_count` with `hint` from P0198's `active_interval`,
  `hplace` from `nSlots_eq`, and the count bounded by `everActive_sub`.
- `Pool.P0204.Places`, `places_listOcc`, `places_capSort`: the layout predicate and its instances (duplicate-free
  list layouts that fit; P0111's capped entry-order layout when `V.card ≤ S`).

**Tests** (`Pool/P0204/Tests.lean`).
- `parT`: one copy, a slot position and a BASE position, `Lw = 1`, `cB = 2`. All hypotheses hold (`hqc_parT`,
  `hlev_parT`). The layout places every member set (`places_occT`), so the fit term is exactly `0`
  (`notFit_zero`). `probe_expect_parT_nontrivial` instantiates `probe_expect_le` at `T = 10000`, `L = 40`
  (`Wd = 2√1600000 + 240 ≤ 2770`, failure term `≤ 2·10⁴·10001·e^{−40} ≤ 1`, via `exp_neg40_le`) and shows the
  expected probing sum is `< S·T = 20000`, i.e. below the trivial pathwise bound `probe_sum_le`. So the bound has
  content in that regime and does not only show that the hypotheses are jointly satisfiable. (The earlier `L = 1`
  instance, which only showed satisfiability, was removed.)
- Negative controls: `not_places_overflow` (two copies, one slot: the capped layout does not place them, so `Fit` is
  a real restriction); `hqc_fails` (with `cB = 1`, `qB·cB = 1/2 ≠ 1`, so B̂ is biased and the mean-zero step fails).

**Why it matters.** With P0187's identity, P0189's BASE term and P0186's ALG walk, this is the probing third of
P0166's C9 for **P0181's uniform-rate process** (every member probed at the same rate 1/S). It is not a route to
P0161's `DZStepAt`: P0161's "constant" refers to BASE's rate q, and the √(nT/q) step needs P0150's thread-dependent
probe rates, which P0181's layout cannot express (the thread-rate process is P0194). What remains for the probing third: the fit/pool-size
probability (2), the marginalization step (5), and optionally lifetime-scale widths (4).
