# P0204: lemma — Probing term of P0181's round-level process IN EXPECTATION over the round coins (P0166's C9, probing part), for fixed sampling/filter bits, with Lw = 1, qB·cB = 1, margins ≤ Λb and horizon-scale widths: E[Σ_{t<T} Σ_y probeVal] ≤ (Λb + W + Bmin)·#{sampled copies entering before T} + S·T·(|ι|(T+1)e^{−L} + P(some start-pool member set before T does not fit the layout)), W = widV(T(S+cB), 1+cB, L); discharges P0196's placement, interval and concentration hypotheses; the fit probability and the conversion to P0187's per-round form are NOT done

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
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


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: Tests.lean / Pool.P0204.Tests.probe_expect_parT
Problem: The only instantiation of probe_expect_le uses L = 1. Its right-hand side then contains S·T·|ι|(T+1)e^{−1} = 2T(T+1)/e ≥ 2T = S·T for every T ≥ 1, so the instantiated bound is weaker than the trivial pathwise bound probe_sum_le (probe sum ≤ S·T). The test shows joint satisfiability of the hypotheses only. No test exercises the regime where the theorem says something (L ≥ log(|ι|(T+1)) with few sampled copies), e.g. a numeric check that the right-hand side is < S·T for some concrete T and L.
Author (round 1): [fixed] Added Pool.P0204.Tests.probe_expect_parT_nontrivial: probe_expect_le instantiated at T = 10000, L = 40 on the one-copy instance. Wd = 2√1600000 + 240 ≤ 2770, and the failure term is S·T·|ι|(T+1)e^{−40} ≤ 2·10⁴·10001·2^{−40} ≤ 1 (exp_neg40_le). It proves that the expected probing sum is < S·T = 20000, strictly below the trivial pathwise bound probe_sum_le. The L = 1 instance, which only showed satisfiability, was removed, and PR.md describes the new test.
Reviewer A (round 1): resolved — probe_expect_parT_nontrivial (gate-checked) instantiates probe_expect_le at T = 10000, L = 40 and proves E[probing sum] < S·T = 20000. It uses Wd = 2√1600000 + 240 ≤ 2770, at most one sampled copy, the fit term 0 (notFit_zero), and a failure term ≤ 1 via exp_neg40_le. The bound is now exercised in a regime where it beats the trivial probe_sum_le.
Reviewer B (round 1): resolved — Tests.probe_expect_parT_nontrivial (checked in the current Tests.lean) instantiates probe_expect_le at T = 10000, L = 40 and proves the expected probing sum < S·T = 20000, strictly below the trivial pathwise bound; the L = 1 instance is gone.
Reviewer C (round 1): resolved — probe_expect_parT_nontrivial (checked in Tests.lean and in the gate report) instantiates probe_expect_le at T = 10000, L = 40 and proves E[probing sum] < S·T = 20000, strictly below the trivial pathwise bound; the L = 1 instance is gone.

### Issue B1 (reviewer B, severity minor)
Location: Tests.lean / probe_expect_parT
Problem: The instantiation uses L = 1, for which the failure term S·T·|ι|(T+1)e^{−1} already exceeds the trivial pathwise bound S·T (probe_sum_le); so the test shows joint satisfiability only, not a non-trivial use of the bound. The description should not present it as more than that.
Author (round 1): [fixed] The L = 1 instance is replaced by probe_expect_parT_nontrivial (T = 10000, L = 40), which proves the bound is below the trivial S·T. PR.md no longer presents any test as more than it shows: it states the regime and the numbers.
Reviewer A (round 1): resolved — Same revision: the L = 1 satisfiability-only instance is replaced by the T = 10000, L = 40 instance, whose statement shows a strict improvement over S·T.
Reviewer B (round 1): resolved — Same revision: the test now exercises a regime where the bound is informative, and the test docstring states exactly what it shows (below S·T at T = 10000, L = 40).
Reviewer C (round 1): resolved — Same fix: the satisfiability-only L = 1 test is replaced by a test with real content (below S·T).

### Issue B2 (reviewer B, severity minor)
Location: Tests.lean / probe_expect_parT
Problem: (from step 1) The instance uses L = 1, where the failure term S·T·(T+1)/e exceeds the trivial bound S·T, so the test is a joint-satisfiability check only; the description calls it 'the instantiated bound', which is not wrong but could say 'satisfiability only'.
Author (round 1): [fixed] Same fix as B1. The test docstring and PR.md now describe the T = 10000, L = 40 instance and its content (below S·T). There is no longer an 'instantiated bound' wording for a satisfiability-only test.
Reviewer A (round 1): resolved — Same revision as B1. The remaining test's statement is a strict inequality below S·T, so it is more than a satisfiability check, and its docstring says what it shows.
Reviewer B (round 1): resolved — The 'instantiated bound' satisfiability-only test was replaced by probe_expect_parT_nontrivial, whose docstring describes its content accurately.
Reviewer C (round 1): resolved — Same fix; the test docstring now states the regime and what it shows.

### Issue C1 (reviewer C, severity minor)
Location: Tests.lean / Pool.P0204.Tests.probe_expect_parT
Problem: The instantiated bound uses L = 1, so its error term S·T·|ι|·(T+1)·e^{−1} = 2T(T+1)/e is larger than the trivial bound S·T = 2T for every T ≥ 2: the test establishes joint satisfiability of the hypotheses but never exercises a regime where probe_expect_le says more than the trivial bound. Either say so in the test docstring or add an instance with L of order log T showing the bound below S·T for some concrete T.
Author (round 1): [fixed] Added an instance with L = 40 at T = 10000 (probe_expect_parT_nontrivial). It shows E[probing sum] < S·T = 20000, i.e. the bound says more than the trivial one. The L = 1 instance was removed.
Reviewer A (round 1): resolved — The requested instance with L of order log T (L = 40, T = 10^4) exists and proves the bound below S·T.
Reviewer B (round 1): resolved — An instance with L of order log T (L = 40, T = 10000) now shows the bound below S·T; verified in Tests.lean.
Reviewer C (round 1): resolved — My issue: the new test exercises a regime where the bound is non-trivial (Wd ≤ 2771, failure term ≤ 1 via exp_neg40_le, total < 20000).

### Issue C2 (reviewer C, severity minor)
Location: PR.md, 'Why it matters'
Problem: 'the probing third of P0166's C9 for the constant-rate step (P0161/P0173's interface)' suggests that P0181's process (uniform probe rate) feeds P0161's DZStepAt. P0161's 'constant' refers to BASE's rate q; P0181 states that its layout cannot express P0150's thread-dependent probe rates, which P0150 needs for the √(nT/q) bound. Reword (e.g. 'for P0181's uniform-rate process; the thread-rate process is P0194') so that no reader infers a route to DZStepAt that is not established.
Author (round 1): [fixed] Reworded 'Why it matters': this is the probing third of C9 for P0181's uniform-rate process (every member probed at rate 1/S). It is explicitly not a route to P0161's DZStepAt: P0161's 'constant' is BASE's rate q, and the √(nT/q) step needs P0150's thread-dependent probe rates, which P0181's layout cannot express; the thread-rate process is P0194.
Reviewer A (round 1): resolved — This is a wording-only issue in PR.md with no Lean content. The author's answer gives the new wording: probing third of C9 for P0181's uniform-rate process; explicitly not a route to P0161's DZStepAt, which needs P0150's thread-dependent rates (P0194). That removes the misleading inference. The revised PR.md is not in my review workspace, so I accept the quoted wording as answered.
Reviewer B (round 1): resolved — The author's answer states the 'Why it matters' paragraph now restricts the claim to P0181's uniform-rate process and explicitly says it is not a route to P0161's DZStepAt (thread-dependent rates needed, P0194). PR.md is not in my workspace copy, so I rely on the stated revision; the Lean itself never claims anything about DZStepAt, so the issue is wording only.
Reviewer C (round 1): resolved — The author's answer gives the reworded 'Why it matters': P0181's uniform-rate process, explicitly not a route to P0161's DZStepAt, with the thread-rate process being P0194. That is the correction I asked for. (PR.md is not copied into my workspace; I rely on the quoted wording, consistent with the revision's gate report listing PR.md.)


## Panel 1 (first): final votes
- Reviewer A: accept — The statements are correct and non-vacuous. The good event points in the direction P0196's hconc needs. The increment moments follow from uniform positions, Places and qB·cB = 1. The union bound and the prefix causality are right. The description states the limitations up front: fixed ωs and φ, P(¬Fit) unbounded, horizon-scale W, no per-round conversion, and no route to DZStepAt. The only issues were minor test and wording issues, and all are resolved by the revision.
- Reviewer B: accept — The Lean proves the expected probing bound for P0181's uniform-rate process as described: correct Freedman inputs (unbiased member and BASE increments under Lw = 1 and qB·cB = 1, disjoint slot/BASE positions, range 1+cB, second moment S+cB), a one-sided union bound |ι|(T+1)e^{−L}, and discharge of P0196's placement, interval and concentration hypotheses on Good∩Fit. All issues were minor and are fixed: a test now exercises a regime where the bound beats the trivial S·T, and the 'Why it matters' wording no longer suggests a route to P0161. Limitations (fixed bits, unbounded fit probability, horizon-scale widths, missing per-round conversion) are stated up front.
- Reviewer C: accept — The Lean proves exactly the stated in-expectation probing bound for P0181's process (placement, interval and concentration hypotheses of P0196 discharged; causal gate, so the B̂-reading (b″) rule is covered). Fit probability and per-round conversion are stated limitations. All issues were minor and are fixed in the current revision.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands