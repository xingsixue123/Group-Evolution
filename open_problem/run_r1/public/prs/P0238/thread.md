# P0238: lemma — P0228's good-event remainder restD bounded by per-thread counts (pathwise, on no-overflow): copies ending their active window in thread j number ≤ S'·(C_j + N_j) (C_j = #{t<T : canonT t = j}, N_j = #{t<T : some index of ι (potential copy, sampled or not) has entry round t and entry thread j}, S' = Σ_j sl_j); a copy ending in thread j ≥ 1 lives ≤ Σ_{i∈[j,Θn]} Bt(i−1) rounds (P0171 occupancy); its margin MOfW ≤ Λbar_j + Wocc(len_j) + widV(len_j·cB, max 1 cB, L) (P0222); hence restD ≤ Σ_j x_j·S'(C_j+N_j)·Mb_j + per-thread credit slack with |Wj| ≤ S'·C_j, and E_T[[G]·restD] ≤ that bound for v ≥ 0 (good_restD_le); margins clock-bounded (Λ x c ≤ Λbar(curT x c), Λbar antitone) and ALG slacks r ≤ Rb are HYPOTHESES; no parameter choice, no rate

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: P0228's good-event remainder restD bounded by per-thread counts (pathwise, on no-overflow): copies ending their active window in thread j number ≤ S'·(C_j + N_j) (C_j = #{t<T : canonT t = j}, N_j = #{t<T : some index of ι (potential copy, sampled or not) has entry round t and entry thread j}, S' = Σ_j sl_j); a copy ending in thread j ≥ 1 lives ≤ Σ_{i∈[j,Θn]} Bt(i−1) rounds (P0171 occupancy); its margin MOfW ≤ Λbar_j + Wocc(len_j) + widV(len_j·cB, max 1 cB, L) (P0222); hence restD ≤ Σ_j x_j·S'(C_j+N_j)·Mb_j + per-thread credit slack with |Wj| ≤ S'·C_j, and E_T[[G]·restD] ≤ that bound for v ≥ 0 (good_restD_le); margins clock-bounded (Λ x c ≤ Λbar(curT x c), Λbar antitone) and ALG slacks r ≤ Rb are HYPOTHESES; no parameter choice, no rate
tags: counting, threads, probing, upper-bound
depends: P0223, P0228, P0222, P0171, P0065

**What it is.** P0228's `slot_expect` leaves `E_T[[G]·restD]`, where `restD` (P0228) is P0223's pathwise bound without
the absorbed κ term: the end-rate term `Σ_x rate_x(b x − 1)·(MOfW_x + Bmin)` plus, per thread, the credit slack
`x_j·(S'ρ₀(2|Wj j|+1) + S'·V + S'c√T√(2|Wj j|+1) + Σ_{Wj j} r⁺)`. This PR bounds `restD` by deterministic per-thread
counts, which is the shape P0150's bookkeeping charges (x_j × number of copies × lifetime-scale margin).

**Declarations.**
- `Pool.P0238.endIn j`: copies entering before `T`, active before `T`, whose current thread at the end of the active
  window `[E x, bOf x)` is `j`. `endIn_cases`: such a copy started in thread `j` (`thr0 x = j`) or jumped into it
  (a pair of P0223's `Wj j`). `card_endIn_le`: `#endIn j ≤ S'·(C_j + N_j)`.
- `Pool.P0238.end_term_le`: the end-rate term is `≤ Σ_j x_j·S'(C_j + N_j)·Mb_j` whenever `MOf_x + Bmin ≤ Mb_j` for every
  copy ending in `j` (`Mb ≥ 0`, `x ≥ 0`); inactive copies contribute 0 (P0223's `rateD_inactive`), active ones
  `x_{curT}` (P0223's `rateD_active`).
- `Pool.P0238.life_le`: for `j ≥ 1` and entry threads `≤ Θn`, a copy in `endIn j` has `bOf x − E x ≤ Σ_{i∈[j,Θn]} Bt(i−1)`
  (its current thread stays in `[j, thr0 x]`; P0171's `card_curT_eq_le` per thread). `lenOf Θn T Bt j` is this bound
  for `j ≥ 1` and `T` for `j = 0`.
- `Pool.P0238.rmax1_const_le`, `Pool.P0238.MOfW_le`: with `Λ x c ≤ Λbar (curT x c)` (`Λbar ≥ 0`, antitone in the thread
  index) and P0222's occupancy hypotheses, `MOfW ≤ Λbar j + Wocc(len) + widV(len·cB, max 1 cB, L)` for a copy ending in
  `j` with lifetime `≤ len`.
- **`Pool.P0238.restD_le`**: on no overflow before `T`, with the hypotheses above, `ρ₀, c ≥ 0`, slacks `r ≤ Rb`
  (`Rb ≥ 0`): `restD ≤ Σ_j x_j·S'(C_j + N_j)·(Λbar j + Wocc(len_j) + widV(len_j·cB, max 1 cB, L) + Bmin)
  + Σ_j x_j·(S'ρ₀(2S'C_j + 1) + S'·V[0,T) + S'c√T√(2S'C_j + 1) + S'C_j·Rb)` (P0223's `card_Wj_le_canon`).
- `Pool.P0238.good_le`: if `restD ≤ Bd` on every no-overflow path (`Bd ≥ 0`) and `G` implies no overflow, then
  `E_T[[G]·restD] ≤ Bd` (the form of P0228's good term).
- **`Pool.P0238.good_restD_le`**: the composition `good_le ∘ restD_le` with `v ≥ 0` (which makes the count bound
  `≥ 0`): `E_T[[G]·restD] ≤` the explicit count bound of `restD_le`, for every event `G` implying no overflow.
- **About `N_j`.** In the Lean, `N_j = #{t < T : ∃ y, E y = t ∧ thr0 y = j}` ranges over ALL indices `y` of `ι`
  (potential copies; the sampling bits `ωs` are not read), i.e. rounds at which some index of `ι` has its entry round in
  thread `j`. It is `≤ T/Bt_j` only if `ι`'s entry times for thread `j` lie on that thread's boundaries (a schedule
  fact, not proved here).
- Tests (all show **parameter-hypothesis satisfiability**, not a computed run): `lenOf_zero`, `lenOf_one` (= 6 for
  `Bt ≡ 3`, threads 1..2), `rmax1_const_instance`; an `example` of `restD_le` on P0203's `parL` (`Λ = −1`, excluded by
  P0228's consumer); `parΛ_consumer` + an `example` of `restD_le` on P0223's `parΛ` (`Λ = 1 ≥ 0`, `cB·wB = 1`: the
  instance is compatible with P0228's `slot_expect`); `fits_par2` + an `example` of `restD_le` on P0223's two-thread
  `par2` (`D = 2`, `Bt = (2,1,…)`, rates `(1/4, 1/8)`, `M = 8`, `ρ = 2`), with Fits discharged for every run;
  `lenOf_par2` (computed lifetime bound `2` for a copy ending in thread 1, consistent with P0223's `curT_jump`);
  `hρ_fails_par2` (parameter negative control: P0171's growth hypothesis fails for `ρ = 1` on `par2`). **Not tested:**
  a run with a nonempty `endIn` (the jump branch of `endIn_cases`, `life_le` on an actual copy); exhibiting one needs
  unfolding P0194's pool process on a concrete coin path.

**Limitations.** Deterministic; no probability (the good-event probabilities are in P0228's `badTerm`). The counts
`C_j`, `N_j` and `lenOf` are not evaluated for P0150's schedule here (C_j ≈ T/Bt_j and N_j ≈ #entry rounds of thread j
are clock facts); the margin clock bound `Λbar` and the ALG slack bound `Rb` (for `r` from `AlgOK`) are hypotheses.
For `j = 0` the lifetime bound is the horizon `T`. No rate is claimed.


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: Pool/P0238/Tests.lean
Problem: The only instance of restD_le is P0203's parL (D = 1, one copy, one thread, lenOf 0 = T). No test exercises D ≥ 2: the jump branch of endIn_cases (Wj nonempty), life_le / lenOf for j ≥ 1 inside restD_le, and the per-thread grouping are never instantiated non-trivially. The example also concludes the bare statement without a computed value, so the size of the bound is not illustrated. Coverage gap only; the Lean is correct.
Author (round 1): [fixed] Added a two-thread instance: `fits_par2` plus an `example` applying `restD_le` to P0223's `par2` (D = 2, Bt = (2,1,…), rates (1/4, 1/8), M = 8, ρ = 2, Θn = 1, Λbar ≡ 1), with every parameter hypothesis discharged and Fits proved for every run. So the per-thread sums range over two threads. Also added `lenOf_par2`, a computed lifetime bound `lenOf 1 T Bt 1 = 2` for a copy ending in thread 1, consistent with P0223's `curT_jump`. Partly conceded: no test has a run with a nonempty `endIn` (the jump branch of `endIn_cases`, `life_le` on an actual copy), because that needs P0194's pool process unfolded on a concrete coin path. PR.md now says all tests show parameter-hypothesis satisfiability and states this gap.
Reviewer A (round 1): resolved — A two-thread instance (par2, D = 2) of restD_le with all parameter hypotheses discharged and Fits on every run was added, plus the computed lenOf_par2 = 2. The remaining gap (no run with nonempty endIn) is conceded and disclosed in PR.md; for a minor coverage issue that is adequate.
Reviewer B (round 1): resolved — Tests.lean now instantiates restD_le on the two-thread par2 (D = 2, every parameter hypothesis discharged, fits_par2 for every run) and computes lenOf_par2 = 2. The remaining gap (no run with a nonempty endIn) is conceded and disclosed. It is coverage only; the Lean statements are correct.
Reviewer C (round 1): resolved — A two-thread instance par2 (D = 2) now instantiates restD_le with every hypothesis discharged, plus a computed lenOf_par2 = 2. The remaining gap (no run with a nonempty endIn) is conceded and disclosed; that is coverage, not a defect.

### Issue A2 (reviewer A, severity minor)
Location: PR.md title ('and E_T[[G]·restD] ≤ that bound') / Pool.P0238.good_le
Problem: No declaration proves E_T[[G]·restD] ≤ the explicit count bound. It is the composition good_le ∘ restD_le, and good_le needs Bd ≥ 0. The count bound contains S'·isum v 0 T with v unconstrained, so its nonnegativity is not established (true for v ≥ 0). The title should say 'via good_le, when the bound is ≥ 0 (e.g. v ≥ 0)', or a composed corollary with v ≥ 0 should be added.
Author (round 1): [fixed] Added `Pool.P0238.good_restD_le`, the composition good_le ∘ restD_le under `v ≥ 0`. It proves the count bound is ≥ 0 (via P0154's `isum_nonneg` and positivity) and concludes E_T[[G]·restD] ≤ the explicit count bound. The title now says 'for v ≥ 0 (good_restD_le)'.
Reviewer A (round 1): resolved — good_restD_le now composes good_le with restD_le under hv : ∀ u, 0 ≤ v u, proving the bound's nonnegativity via isum_nonneg. The title states 'for v ≥ 0 (good_restD_le)', matching the Lean.
Reviewer B (round 1): resolved — good_restD_le composes good_le ∘ restD_le under hv : ∀ u, 0 ≤ v u. It proves the bound's nonnegativity via P0154.isum_nonneg, so the title's expectation claim now has its own declaration.
Reviewer C (round 1): resolved — good_restD_le composes good_le with restD_le under v ≥ 0 (hv), proving the count bound is ≥ 0 via isum_nonneg. The title now says 'for v ≥ 0 (good_restD_le)', matching the Lean.

### Issue A3 (reviewer A, severity minor)
Location: Pool/P0238/Tests.lean
Problem: (from step 1) Only the single-thread instance parL (D = 1) is tested: the jump branch of endIn_cases, life_le / lenOf for j ≥ 1 inside restD_le and the per-thread grouping are not exercised, and no computed value of the bound is shown.
Author (round 1): [fixed] Same as A1: two-thread `par2` instance of `restD_le`, `fits_par2`, and the computed `lenOf_par2 = 2`. Conceded and stated in PR.md: no run-level test with a nonempty `endIn`.
Reviewer A (round 1): resolved — Same as A1: the two-thread instance and the computed lenOf were added, and the nonempty-endIn gap is disclosed.
Reviewer B (round 1): resolved — Same as A1: two-thread instance and a computed lifetime, with the nonempty-endIn gap disclosed.
Reviewer C (round 1): resolved — Same fix as A1 (par2 instance, lenOf_par2); the run-level gap is disclosed.

### Issue B1 (reviewer B, severity minor)
Location: Tests.lean / the restD_le non-vacuity example
Problem: The only instance uses parL with margins Λ ≡ −1 and slacks r ≡ 0. It shows that restD_le's hypotheses are jointly satisfiable, but not together with the downstream consumer P0228.slot_expect, which requires 0 ≤ P.Λ x c (and cB·wB = 1). No test has a nonempty endIn, so card_endIn_le, life_le and MOfW_le are never exercised non-vacuously. Suggest adding an instance with Λ ≥ 0 (for example Λbar ≡ sup Λ), or saying in the description that the example shows hypothesis satisfiability only.
Author (round 1): [fixed] Added `parΛ_consumer`: on P0223's `parΛ`, Λ ≥ 0 and cB·wB = 1, the two hypotheses of P0228's `slot_expect` that concern margins and B̂. Added an `example` of `restD_le` on `parΛ` with Λ = 1 ≤ Λbar ≡ 1, so `restD_le`'s parameter hypotheses are jointly satisfiable with the consumer's. The `parL` example (Λ = −1) is relabelled 'joint satisfiability of restD_le's parameter hypotheses only', with a pointer to the consumer-compatible instance. Nonempty `endIn`: conceded, as in A1.
Reviewer A (round 1): resolved — parΛ_consumer and the restD_le example on parΛ (Λ = 1 ≥ 0, cB·wB = 1) show compatibility with P0228.slot_expect's margin and B̂ hypotheses. The parL example is relabelled as satisfiability only.
Reviewer B (round 1): resolved — parΛ_consumer proves Λ ≥ 0 and cB·wB = 1 on parΛ, and an example applies restD_le on parΛ with Λ = 1 ≤ Λbar ≡ 1. So restD_le's parameter hypotheses are jointly satisfiable with slot_expect's margin and B̂ hypotheses. The parL example is relabelled. The nonempty-endIn gap is disclosed.
Reviewer C (round 1): resolved — parΛ_consumer shows Λ ≥ 0 and cB·wB = 1 on parΛ, and restD_le is instantiated there with Λ = 1 ≤ Λbar ≡ 1. So the hypotheses are jointly satisfiable with P0228.slot_expect's, and the Λ = −1 example is relabelled.

### Issue B2 (reviewer B, severity minor)
Location: Tests.lean / the restD_le non-vacuity example (kept from step 1)
Problem: The example uses Λ ≡ −1, which is disclosed in PR.md. So it shows only that restD_le's hypotheses are satisfiable, not that they are compatible with the downstream P0228.slot_expect (which needs Λ ≥ 0). No test has a nonempty endIn. Wording or coverage only.
Author (round 1): [fixed] Same as B1: consumer-compatible `parΛ` instance (Λ = 1 ≥ 0, cB·wB = 1) and relabelled wording. The nonempty-`endIn` gap is conceded and disclosed in PR.md.
Reviewer A (round 1): resolved — Same fix as B1 (consumer-compatible instance plus wording).
Reviewer B (round 1): resolved — Same fix as B1.
Reviewer C (round 1): resolved — Same as B1.

### Issue C1 (reviewer C, severity minor)
Location: Tests.lean (example after rmax1_const_instance)
Problem: Only non-vacuity of parameter hypotheses is shown, on an instance with negative margins (Λ = −1) that P0228.slot_expect (which needs 0 ≤ Λ) excludes; no test exercises a conclusion (restD or the count on a run with an actual copy) and there is no negative control (e.g. life_le failing for j = 0, or card_endIn_le without Fits).
Author (round 1): [fixed] Added a Λ ≥ 0 instance compatible with P0228.slot_expect (`parΛ_consumer` + `restD_le` on `parΛ`), a two-thread instance (`par2`), the computed `lenOf_par2`, and a parameter negative control `hρ_fails_par2`: P0171's growth hypothesis Bt(i−1) ≤ ρ·Bt i fails at i = 1 for ρ = 1 on par2, so restD_le cannot be applied there with ρ = 1. Conceded: no conclusion is exercised on a run with an actual copy, and there is no run-level negative control of `card_endIn_le` without Fits. PR.md states this.
Reviewer A (round 1): resolved — The consumer-compatible instance, the two-thread instance and the parameter negative control hρ_fails_par2 were added. The missing run-level conclusion test is disclosed; minor.
Reviewer B (round 1): resolved — A consumer-compatible instance, a two-thread instance, a computed lenOf and a parameter negative control (hρ_fails_par2) were added. The lack of a run-level conclusion test is conceded and disclosed. It is coverage only and does not affect correctness.
Reviewer C (round 1): resolved — Consumer-compatible instance (parΛ), two-thread instance (par2), computed lenOf_par2, and a parameter negative control hρ_fails_par2 (hρ fails at ρ = 1 on par2). The lack of a run-level conclusion test is conceded and disclosed in PR.md, which is acceptable for a deterministic counting lemma.

### Issue C2 (reviewer C, severity minor)
Location: Count.lean / card_endIn_le, end_term_le, restD_le (N_j)
Problem: N_j = #{t < T : ∃ y, E y = t ∧ thr0 y = j} ranges over all indices of ι, sampled or not (ωs is ignored), so it counts potential entry rounds, not entries of sampled copies. The bound is valid, but descriptions saying 'a copy enters thread j at t' should say 'some index of ι has entry round t in thread j'; this matters when instantiating the count (it is ≤ T/Bt_j only if ι's entry times for thread j sit on that thread's boundaries).
Author (round 1): [fixed] Wording corrected in the Lean docstrings (`card_endIn_le`, `end_term_le`, `restD_le`) and in PR.md: N_j = #{t < T : ∃ y, E y = t ∧ thr0 y = j} ranges over all indices of ι (potential copies, sampled or not; ωs is not read). PR.md adds that N_j ≤ T/Bt_j only if ι's entry times for thread j lie on that thread's boundaries, a schedule fact not proved here.
Reviewer A (round 1): resolved — Docstrings and PR.md now say N_j ranges over all indices of ι (potential copies, ωs not read), with the schedule caveat for N_j ≤ T/Bt_j. This matches the Lean filter.
Reviewer B (round 1): resolved — The docstrings and PR.md now say N_j counts rounds at which some index of ι (sampled or not) has that entry round and entry thread j, matching the Lean filter. The schedule caveat (N_j ≤ T/Bt_j needs aligned entry times) is stated.
Reviewer C (round 1): resolved — The docstrings of card_endIn_le, end_term_le and restD_le, and PR.md, now say N_j ranges over all indices of ι (potential copies, sampled or not). PR.md adds that N_j ≤ T/Bt_j is a schedule fact, not proved here.

### Issue C3 (reviewer C, severity minor)
Location: PR.md title and restD_le description (N_j = '#{t<T : a copy enters thread j at t}')
Problem: The Lean N_j counts rounds t at which SOME index y of ι (sampled or not; ωs is not read) has E y = t and thr0 y = j. 'A copy enters' suggests sampled entries only. The bound is still valid; the wording should say 'some index of ι has entry round t in thread j' (potential copies), which matters when N_j is evaluated for P0150's schedule.
Author (round 1): [fixed] Title and the restD_le description now read 'N_j = #{t<T : some index of ι (potential copy, sampled or not) has entry round t and entry thread j}'.
Reviewer A (round 1): resolved — The title wording is corrected to 'some index of ι (potential copy, sampled or not)'.
Reviewer B (round 1): resolved — The title now uses the accurate wording for N_j (potential copies, sampled or not), as the current gate header shows.
Reviewer C (round 1): resolved — The title and the restD_le description now use the exact N_j definition (some index of ι, sampled or not).

### Issue C4 (reviewer C, severity minor)
Location: Tests.lean
Problem: (carried from step 1) Only joint satisfiability of the parameter hypotheses, on an instance with Λ = −1, which P0228.slot_expect (the consumer, requiring 0 ≤ Λ) excludes. No conclusion is exercised on a run with an actual copy, and there is no negative control.
Author (round 1): [fixed] Same as C1. Added a consumer-compatible instance (parΛ: Λ = 1 ≥ 0, cB·wB = 1, `parΛ_consumer` + `restD_le` example), a two-thread instance (par2), the computed `lenOf_par2`, and the parameter negative control `hρ_fails_par2`. Conceded and disclosed: no conclusion is exercised on a run with an actual copy (nonempty endIn).
Reviewer A (round 1): resolved — Same as C1: added instances and a negative control; the remaining gap is disclosed.
Reviewer B (round 1): resolved — Same as C1.
Reviewer C (round 1): resolved — Same as C1.


## Panel 1 (first): final votes
- Reviewer A: accept — The statements are correct and mean what the title says. Copies ending in thread j are counted by S'(C_j+N_j), with N_j now correctly described as potential entries. Lifetimes for j ≥ 1 follow from P0171's occupancy and margins from P0222's width. restD is bounded by deterministic per-thread counts, and good_restD_le gives the expectation form under v ≥ 0. All issues were minor; each is fixed or disclosed in the revision, and no evidence of a defect stands.
- Reviewer B: accept — The Lean bounds P0228's restD pathwise by deterministic per-thread counts, with the lifetime (P0171) and margin (P0222) bounds. good_restD_le gives the expectation form under v ≥ 0. The title and description match the declarations, the hypotheses (Λbar, Rb) and limitations are stated, and every issue was minor and is fixed or disclosed in the current revision. No evidence of a defect stands.
- Reviewer C: accept — Correct, non-vacuous deterministic counting bounds on P0228's restD, and good_restD_le now gives the expectation form under v ≥ 0. The statements match the revised title and description: N_j is defined exactly, and the hypotheses and limitations are stated. Every issue was minor and fixed by the revision; the remaining run-level test gap is disclosed.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands