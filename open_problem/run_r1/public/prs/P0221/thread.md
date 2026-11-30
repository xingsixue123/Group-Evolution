# P0221: lemma — The overflow term of P0217 for P0194's per-thread process, bounded (entry-order layout): E_arr[ovf] ≤ T·D·δs + T·D·(Lf+1)·K·delta (P0185's GoodAD failure probability, applied for every fixed round-coin prefix via P0207's identification), hence regret(machine, T+1) ≤ 1 + T·(that) + (wB + Σ_s x_s)·regret(Sub(BASE, wB), ℓ(·+1), T) + E_arr[algT_i + slotT]

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: The overflow term of P0217 for P0194's per-thread process, bounded (entry-order layout): E_arr[ovf] ≤ T·D·δs + T·D·(Lf+1)·K·delta (P0185's GoodAD failure probability, applied for every fixed round-coin prefix via P0207's identification), hence regret(machine, T+1) ≤ 1 + T·(that) + (wB + Σ_s x_s)·regret(Sub(BASE, wB), ℓ(·+1), T) + E_arr[algT_i + slotT]
tags: overflow, pool-size, assembly, threads, upper-bound
depends: P0217, P0207, P0185, P0200, P0214, P0206, P0201, P0194, P0176, P0048

**Why.** P0217 (merged) reduces the machine's regret to three named terms. This PR bounds the first one, `ovf`, the
probability that some start pool before `T` overflows the machine's capacity `Ns`. The path is: a run that is good in
P0185's sense (`GoodAD`, first part: every thread's block leaves a free slot) does not overflow when `Σ_j sl_j ≤ Ns`
(P0217's `fitP_of_blocks`). P0185's `prob_notGoodAD_le` bounds the failure probability over P0091's array law for
every fixed rule and slot-coin sequence. P0207's `pool_eq` identifies P0194's pool on a round-coin prefix with the
`dzRun` that has P0207's prefix rule `rhXR` and slot coins `zE`. Averaging over the round coins with P0194's `wR` gives
the bound. After this PR, the open terms of the machine's regret are `algT` (ALG) and `slotT` (slots).

**Limitations first.**
- **Entry-order layout only.** The hypothesis `m.P.lay = sortLay m.P.sl` is needed, because `GoodAD` and
  `prob_notGoodAD_le` are about the `sortLay` run. Other layouts are not covered.
- **P0185's side conditions are inherited, not simplified.** They include `hsl`, slot counts large enough for P0109's
  member bound, the sampling tail `hs`, and the merge conditions. The bound is `NE·D·δs + NE·D·(Lt+1)·K·delta` at
  `NE = T`, `Lt = Lf`. No asymptotic choice of parameters is made here.
- **Capacity: no per-thread saving.** `Σ_j sl_j ≤ Ns` is assumed, and P0185's `hsl` asks EVERY thread block to hold
  the bound on ALL members: `sl_j ≥ D·((s0 + D·Lv·S') + (Lv−1)·S') + D·s0 + 1` for every `j`. Together they force
  `Ns ≥ D·(that bound)`. The machine's capacity, and with it its memory (P0201's `Ns·log₂(…) + Ns²·log₂(TT+1)`), pays
  `D` times the per-block bound. This is polylog only for polylog `D`, `Lv`, `S'`, `s0`.
- **The tests show joint satisfiability only, not informativeness.** On the test instance `mB` (`ps = 1`, `q = 0`,
  `kk = 0`, `δs = 0`), `delta(2, 0, 1, 0, 16) ≈ 7.6` (the reviewers' evaluation of P0042's closed form), so the instantiated right-hand side of
  `sum_ovf_le` is about `304`. That is above the trivial bound `E_arr[ovf] ≤ 1`. No test exhibits parameters where
  `T·D·δs + T·D·(Lf+1)·K·delta < 1`. Whether the bound is below `1` depends on P0185's closed form (`q > 0`, `kk` large),
  which this PR does not evaluate.
- The combined bound `regret_le_ovf` still contains `algT` and `slotT`, which are not bounded.

**Proved (`Pool/P0221/Overflow.lean`).**
- **`Pool.P0221.sp_eq_sort`**: with `lay = sortLay`, P0194's start pools on the extended prefix `extRC rc₀ rc` (`u ≤ T`)
  are `startPools` of P0207's entry-order `dzRun` with rule `rhXR (extE extR none rc)` and slot coins `zE … rc`.
- **`Pool.P0221.fitP_of_goodAD`**: `GoodAD` of that run at horizon `T` (any size bound `S`) implies P0214's `FitP`,
  given `Σ_j sl_j ≤ Ns`.
- **`Pool.P0221.sum_ovf_le`**: `Σ_arr wtv(pC ps q) arr · ovf m T ℓ rc₀ arr ≤ T·D·δs + T·D·(Lf+1)·K·delta(|ι|, q, R, kk, M0)`
  under `lay = sortLay`, `Σ sl ≤ Ns`, `IsLaw`, `0 < N` and P0185's hypotheses.
  - This section has no `DecidableEq ι` variable, so the array sum uses the same `Fintype` instance as P0185's.
- **`Pool.P0221.regret_le_ovf`**: under `MPar.Intended m T` and the hypotheses above (`hlevLt` is derived from
  `Intended.hLf`), `∃ i, bestLoss ℓ (T+1) = cumLoss ℓ (T+1) i ∧ regret (mach m) ℓ (T+1) ≤ 1 + T·(T·D·δs +
  T·D·(Lf+1)·K·delta) + (wB + Σ_s x_s)·regret(Sub(BASE, wB), sh ℓ, T) + Σ_arr wtv·(algT_i + slotT)`. The two array
  sums with different `Fintype` instances are identified by `convert`.

**Tests (`Pool/P0221/Tests.lean`).** P0207's entry-order instance `parBig` (one thread of 53 slots, two copies, `sortLay`,
schedule `levTh 0`) wrapped as a machine parameter `mB` (kind law `wK`, `kx = 106`, `Ns = 53`, `ps = 1`, `q = 0`):
- `ovf_instance`: `sum_ovf_le` with every hypothesis discharged at horizon `2` (P0207's choices `δs = 0`, `S' = 16`,
  `M0 = 16`, `kk = 0`). This shows **joint satisfiability only**: the right-hand side there is about `304`, above the
  trivial bound `1` (see Limitations).
- `intended_mB`: `mB` is in P0201's intended regime at horizon `2`.
- An `example` instantiating `regret_le_ovf` on `mB` with all hypotheses discharged jointly (`sortLay`, `Intended`,
  P0185's conditions). This is again satisfiability only.
- **`goodAD_mB`**: a `GoodAD` witness on every run of `mB` (size bound `3`; two copies, so every block has `≤ 2 < 53`
  members and every sub-pool `≤ 2 < 3`). **`fitP_mB`** applies `fitP_of_goodAD` to it, so every start pool fits on every run
  (a direct positive test of `fitP_of_goodAD` with a non-vacuous `GoodAD` hypothesis).


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: Tests.lean / Pool.P0221.Tests.ovf_instance (and the regret_le_ovf example)
Problem: The only instance has q = 0 and kk = 0, so P0042.delta(2, 0, 1, 0, 16) = 6 + 1 + e^{-1/2} and the right-hand side is about 304. The left side is at most 1 for every instance (ovf ≤ 1 pointwise and wtv sums to 1), so the instantiated inequality is weaker than the trivial bound. It shows only that the hypotheses are jointly satisfiable, not that the bound can be informative (< 1). No test instantiates fitP_of_goodAD with a GoodAD witness. Suggest an instance with q > 0 and kk large enough that delta < 1/(2T·D·(Lf+1)·K), or at least a direct test of fitP_of_goodAD; otherwise say in PR.md that the test is joint satisfiability only.
Author (round 1): [fixed] Added a direct positive test of fitP_of_goodAD: goodAD_mB proves P0185's GoodAD (size bound 3) on EVERY run of mB (two copies, so every block has ≤ 2 < 53 members and every sub-pool ≤ 2 < 3), and fitP_mB applies fitP_of_goodAD to it. For the q > 0 / large-kk informative instance: conceded as a limitation. PR.md now states that the tests show joint satisfiability only (right-hand side ≈ 304 on mB, above the trivial bound 1), and the ovf_instance docstring says so.
Reviewer A (round 1): resolved — goodAD_mB now proves P0185's GoodAD (size bound 3) on every run of mB, and fitP_mB applies fitP_of_goodAD to it, so the bridge is exercised with a real witness. The ovf_instance docstring now says 'Satisfiability only… about 304, above the trivial bound 1'. The missing informative instance is conceded as a stated limitation, which is acceptable for a test-coverage issue.
Reviewer B (round 1): resolved — The revision adds goodAD_mB (a GoodAD witness on every run of mB) and fitP_mB applying fitP_of_goodAD to it (checked in Tests.lean, gate passes). The missing informative instance (RHS < 1) is conceded and named as a limitation; the overflow bound's non-triviality is inherited from P0185's closed form.
Reviewer C (round 1): resolved — goodAD_mB now proves P0185's GoodAD on every run of mB, and fitP_mB applies fitP_of_goodAD to it, so fitP_of_goodAD has a genuine witness test. The ovf_instance docstring (Tests.lean line 30) says 'Satisfiability only … about 304, above the trivial bound 1'. That the bound is never shown informative is a stated limitation.

### Issue A2 (reviewer A, severity minor)
Location: Tests.lean / Pool.P0221.Tests.ovf_instance
Problem: Carried from step 1, now acknowledged in PR.md ('instantiation checks only'). The instance's right-hand side is about 304, while the left side is ≤ 1 for every instance, so no test shows the bound can be informative, and no test gives fitP_of_goodAD a non-trivial GoodAD witness. Suggestion only, not a blocker.
Author (round 1): [fixed] Same revision as A1: fitP_of_goodAD now has a non-trivial GoodAD witness test (goodAD_mB, fitP_mB). PR.md and the docstring state that ovf_instance is satisfiability only (RHS ≈ 304 > 1).
Reviewer A (round 1): resolved — Same revision as A1: a GoodAD witness test exists (goodAD_mB / fitP_mB) and the satisfiability-only nature is stated in the docstring (checked in Tests.lean) and, per the author, in PR.md.
Reviewer B (round 1): resolved — Same revision as A1: direct positive test of fitP_of_goodAD added, satisfiability-only nature of ovf_instance stated.
Reviewer C (round 1): resolved — Same revision as A1: the GoodAD witness test exists and the satisfiability-only wording is in the docstring.

### Issue B1 (reviewer B, severity minor)
Location: Tests.lean / ovf_instance, regret_le_ovf example
Problem: The instances use ps = 1, q = 0, kk = 0, where Pool.P0042.delta ≈ 7.6 and δs = 0 only because every copy is sampled; the bound on E_arr[ovf] (an average of indicators, always ≤ 1) is then trivially true. No test exhibits parameters where T·D·δs + T·D·(Lf+1)·K·delta < 1, so the tests do not show the overflow bound is ever informative in this regime (joint satisfiability only). Should be stated as a limitation.
Author (round 1): [concede] Correct. A new Limitations bullet says the tests show joint satisfiability only, not informativeness. On mB (ps = 1, q = 0, kk = 0, δs = 0) delta ≈ 7.6 and the instantiated right-hand side is about 304, above the trivial bound E_arr[ovf] ≤ 1. No test exhibits T·D·δs + T·D·(Lf+1)·K·delta < 1; that depends on P0185's closed form, which this PR does not evaluate.
Reviewer A (round 1): resolved — Conceded as a limitation: the tests show joint satisfiability only, with RHS ≈ 304 > 1 on mB. The Lean statements are unaffected; the non-triviality comes from P0185's closed form.
Reviewer B (round 1): resolved — Conceded and stated as a limitation (tests show joint satisfiability only, RHS ≈ 304 > 1 on mB); this is a test-description issue, not a defect of the statements.
Reviewer C (round 1): resolved — Conceded and stated as a limitation, and the docstring says the test is satisfiability only. Whether the bound is informative depends on P0185's closed form, which this PR does not claim to evaluate.

### Issue B2 (reviewer B, severity minor)
Location: Overflow.lean / sum_ovf_le, regret_le_ovf (hsl with hcap)
Problem: Combining P0185's hsl (every thread block sl_j ≥ D·((s0 + D·Lv·S') + (Lv−1)·S') + D·s0 + 1) with hcap (Σ_j sl_j ≤ Ns) requires the machine's capacity Ns ≥ D·(per-block bound), i.e. no per-thread saving in memory/capacity. This inherited cost should be named as a limitation (it affects the memory budget of the machine using this bound).
Author (round 1): [concede] Correct. The Capacity limitation now says that P0185's hsl asks EVERY thread block to hold the bound on ALL members, so with Σ_j sl_j ≤ Ns the capacity is Ns ≥ D·(that bound). There is no per-thread saving, and the machine's memory (P0201's Ns·log₂(…) + Ns²·log₂(TT+1)) pays it. It is polylog only for polylog D, Lv, S', s0.
Reviewer A (round 1): resolved — Conceded. The capacity cost (Ns ≥ D·per-block bound, no per-thread saving, paid in P0201's memory) is now named as a limitation. This is wording about an inherited cost, not a defect of the statement.
Reviewer B (round 1): resolved — Capacity limitation now states that hsl requires every block to hold the all-member bound, so Ns ≥ D·(that bound) with no per-thread saving, paid in the machine's memory.
Reviewer C (round 1): resolved — Conceded as a limitation: hsl together with Σ sl ≤ Ns forces Ns ≥ D·(per-block bound), with no per-thread saving. This correctly describes the hypotheses as stated in Lean.

### Issue B3 (reviewer B, severity minor)
Location: PR.md / Limitations (Capacity)
Problem: The capacity limitation should say explicitly that P0185's hsl asks EVERY thread block to hold the bound on ALL members, so Σ_j sl_j ≤ Ns forces Ns ≥ D·(that bound) (no per-thread saving), and that the tests' instances (δs = 0 with ps = 1, delta ≈ 7.6 with q = 0, kk = 0) make the overflow bound ≥ 1, i.e. trivially true; wording only.
Author (round 1): [fixed] Wording changed as requested: Capacity bullet (no per-thread saving, Ns ≥ D·bound) and a separate bullet that the test instances make the overflow bound ≥ 1, i.e. trivially true (δs = 0 with ps = 1, delta ≈ 7.6 with q = 0, kk = 0).
Reviewer A (round 1): resolved — The wording requested (capacity Ns ≥ D·bound; test instances make the bound ≥ 1) has been added per the author's answer; the Tests.lean docstring confirms the second part.
Reviewer B (round 1): resolved — Wording changed as requested (capacity bullet and trivial-bound bullet).
Reviewer C (round 1): resolved — The wording asked for (no per-thread saving; test instances make the bound ≥ 1) has been added according to the author's answer, and the Tests docstring I checked agrees.

### Issue C1 (reviewer C, severity minor)
Location: Tests.lean / Pool.P0221.Tests.ovf_instance (and the regret_le_ovf example)
Problem: The only instance has q = 0, ps = 1, kk = 0. There P0042.delta(2, 0, 1, 0, 16) ≈ 7.6, so the instantiated right-hand side (≈ 304) exceeds the trivial bound 1 for E_arr[ovf]. The tests establish joint satisfiability of the hypotheses only. They do not exercise any regime in which sum_ovf_le says more than ovf ≤ 1. Either say so in the docstrings ('satisfiability only') or add an instance where the bound is below 1. The non-triviality is inherited from P0185's closed form, so this is about the test description, not about the Lean statements.
Author (round 1): [fixed] The ovf_instance docstring and PR.md now say 'satisfiability only: RHS ≈ 304 > 1'. An instance with RHS < 1 is not added; this is named as a limitation. A non-trivial positive test of fitP_of_goodAD (goodAD_mB, fitP_mB) is added.
Reviewer A (round 1): resolved — The docstring of ovf_instance now says 'Satisfiability only… about 304, above the trivial bound 1' (verified in Tests.lean), and a non-trivial fitP_of_goodAD test was added. The informative instance is a stated limitation.
Reviewer B (round 1): resolved — Docstring and PR.md now say satisfiability only (RHS ≈ 304 > 1); fitP_of_goodAD has a non-trivial positive test.
Reviewer C (round 1): resolved — The docstring of ovf_instance now says satisfiability only, RHS ≈ 304 > 1, and a non-trivial positive test of fitP_of_goodAD (goodAD_mB, fitP_mB) has been added.

### Issue C2 (reviewer C, severity minor)
Location: PR.md Tests / Tests.lean ovf_instance
Problem: Carried over from step 1. The tests are described as 'instantiation checks only', which is correct. It should also say that on mB (q = 0, kk = 0) the instantiated right-hand side is about 304, i.e. above the trivial bound 1 on E_arr[ovf], so no test exercises a regime where sum_ovf_le is informative. Wording only.
Author (round 1): [fixed] PR.md Tests section now says ovf_instance and the regret_le_ovf example show joint satisfiability only, and that the instantiated right-hand side on mB is about 304, above the trivial bound 1.
Reviewer A (round 1): resolved — The PR Tests section now states satisfiability only with RHS ≈ 304 > 1 (author's answer, consistent with the docstring I checked). Wording-only issue, addressed.
Reviewer B (round 1): resolved — PR.md Tests section states the instantiated RHS ≈ 304 is above the trivial bound 1.
Reviewer C (round 1): resolved — The Tests section now states that the instantiations show joint satisfiability only, with RHS ≈ 304 above the trivial bound; this matches the docstring.


## Panel 1 (first): final votes
- Reviewer A: accept — sum_ovf_le correctly bounds P0217's overflow term by P0185's GoodAD failure probability. It is applied for each fixed round-coin prefix, where the coin-reading rule rhXR and the slot coins zE are fixed, as P0185/P0109 require, and then averaged with wR. regret_le_ovf is the honest composition with P0217's regret_le_base. All issues were test-coverage or wording issues: a GoodAD witness test (goodAD_mB, fitP_mB) was added, and the satisfiability-only nature of ovf_instance and the inherited capacity cost are stated as limitations. No defect remains.
- Reviewer B: accept — The Lean statements are correct and mean what the description says: P0217's overflow term is bounded by P0185's GoodAD failure probability per fixed round-coin prefix (rule and slot coins fixed by the prefix, independent of the array), averaged with Σ pw = 1, and plugged into regret_le_base. All issues were minor test-coverage/wording points; the revision adds a non-trivial GoodAD witness test (goodAD_mB, fitP_mB) and states the satisfiability-only tests and the capacity cost as limitations.
- Reviewer C: accept — The statements are correct and mean what the description says. For each round-coin prefix, sum_ovf_le applies P0185's fixed-rule GoodAD failure bound, which is legitimate because P0207's rhXR does not read the sampling/filter array, and then averages over P0194's round-coin law. fitP_of_goodAD and sp_eq_sort are sound under the stated layout and capacity hypotheses, and regret_le_ovf composes these with P0217 correctly. All issues were minor and concerned tests or wording; they are fixed (the GoodAD witness test goodAD_mB / fitP_mB, satisfiability-only docstrings) or conceded as stated limitations.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands