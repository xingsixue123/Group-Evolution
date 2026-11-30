# P0195: lemma — Interval-uniform Freedman bounds at the ROUND range when one coin step is a unit of B independent rounds (the range limitation conceded in P0191's review): an exponential-moment hypothesis MgfUp (E[e^{κD}] ≤ e^{κ²v} for κ·r ≤ 1) gives P0158's two-sided good event GoodV with failure ≤ 2(T+1)²e^{−L}; a unit made of independent centred rounds, each ≤ r, satisfies MgfUp with range r (not B·r) and variance Σ_t E[g_t²]; P0158's IncrV is a special case

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: Interval-uniform Freedman bounds at the ROUND range when one coin step is a unit of B independent rounds (the range limitation conceded in P0191's review): an exponential-moment hypothesis MgfUp (E[e^{κD}] ≤ e^{κ²v} for κ·r ≤ 1) gives P0158's two-sided good event GoodV with failure ≤ 2(T+1)²e^{−L}; a unit made of independent centred rounds, each ≤ r, satisfies MgfUp with range r (not B·r) and variance Σ_t E[g_t²]; P0158's IncrV is a special case
tags: concentration, rates, threads, upper-bound
depends: P0158, P0149, P0139, P0092, P0023, P0115

**Why.** In P0176/P0191's per-thread process `dzRun` one step of the coin model is a UNIT: a vector of `B`
independent round draws. P0191 applies P0158's Freedman bound to the unit-level slot error, whose only per-step bound
is `B/x` (all `B` rounds may hit the copy's slot). The range then enters the width as `2ρL` with `ρ = B/x`, about
`T/n` in the finest threads at P0166's parameters. P0191 concedes this in review: it is `√(T/n)` too large for P0150
§1.1. Each ROUND's contribution is at most `1/x`, and the unit error is a sum of independent rounds. This PR replaces
P0158's per-step range bound by an exponential-moment hypothesis, which such sums satisfy with the round range. The
width becomes `widV(Σ v, ρ, L) = 2√(L·Σ v) + 2ρL` with `ρ = 1/x`.

**Proved (kernel-checked), `Pool/P0195/MgfConc.lean`.**
- `Pool.P0195.MgfUp ν D r v` (def): for every step `s`, past `ω` and `κ ∈ (0, 1/r s]`,
  `Σ_z ν(z)·exp(κ·D s (ω, z)) ≤ exp(κ²·v s)`.
- `Pool.P0195.interval_tail_mgf`: under `MgfUp` with `v ≥ 0`, for `b ≤ T` and `r ≤ ρ` on `[a, b)`, the gated sum over
  `[a, b)` is `≥ widV(Σ_{[a,b)} v, ρ, L)` with probability `≤ e^{−L}` (P0158's `tuneV` picks `κ`; P0149's
  `tail_of_step` on the compensated increment `κD − κ²v`). Helpers: `Pool.P0195.runSum_comp` (the compensated
  running sum) and `Pool.P0195.runSum_gD_det_le`.
- `Pool.P0195.interval_tail_neg_mgf`: the lower tail, from `MgfUp` for `−D`.
- **`Pool.P0195.prob_not_goodV_mgf`**: P0158's two-sided good event `Pool.P0158.GoodV` (same definition, all
  intervals, interval ranges `ρ a b ≥ r` on `[a, b)`) fails at the horizon with probability `≤ 2(T+1)²e^{−L}`, given
  `MgfUp` for `D` and for `−D`.
- **`Pool.P0195.prod_mgf`**: for `B` independent rounds with weights `w ≥ 0`, `Σ w = 1`, and per-round terms
  `g t` that are centred and satisfy `κ·g t y ≤ 1` where `w y ≠ 0`:
  `Σ_z (∏_t w(z t))·exp(κ·Σ_t g t (z t)) ≤ exp(κ²·Σ_t Σ_y w y·(g t y)²)` (factorization, then P0023's `sum_exp_le`
  per round).
- **`Pool.P0195.mgfUp_of_rounds`**: if a step's coin is `zc : Fin B → Y` with law `∏_t w(zc t)`, and the increment is
  `Σ_t g s ω t (zc t)` with every round term centred and `≤ r s` on the support, and `Σ_t E[g²] ≤ v s`, then
  `MgfUp ν D r v`, with the ROUND range `r s`.
- `Pool.P0195.mgfUp_of_incrV`: P0158's `IncrV ν D r v` implies `MgfUp ν D r v`, so P0158's setting is a special
  case.

**Tests (`Pool/P0195/Tests.lean`).**
- `Pool.P0195.Tests.unit_mgf_round_range` (positive control, the point): a unit of 3 rounds, each a slot hit with
  probability 1/4 and centred error `4·1[hit] − 1 ≤ 3`. The unit error reaches 9, so `IncrV` needs range 9
  (`κ ≤ 1/9`). `prod_mgf` gives the bound at `κ = 1/3`.
- `Pool.P0195.Tests.range_needed` (negative control): one centred round with a rare large outcome
  (`ε = 10⁻⁴`, value `0.9999·100`). At `κ = 1` the range condition fails, and so does the one-round conclusion
  (`E[e^g] ≥ 400 > 3 > e^{E[g²]}`).
- `Pool.P0195.Tests.DU_mgf`, `Pool.P0195.Tests.DU_neg_mgf` (headline lemma exercised): `mgfUp_of_rounds` on a
  concrete unit law. `νU3` is the product PMF on `Fin 3 → Bool` (`νU3_toReal` discharges `hν`), and the unit error
  `DU` is the sum of three round errors in `{−1, 3}` (`DU_snoc` discharges `hD`). `MgfUp` holds with round range 3
  and variance 9, for `DU` and `−DU`. `Pool.P0195.Tests.unit_goodV` feeds both into `prob_not_goodV_mgf` with
  `ρ = 3`. `Pool.P0195.Tests.DU_reaches_nine` shows the unit error reaches 9, so the unit range really is 9 and the
  round range is a real gain.
- `Pool.P0195.Tests.slot_goodV_mgf`: `prob_not_goodV_mgf` instantiated, through `mgfUp_of_incrV`, on P0158's own
  clock-rate slot example (`Pool.P0158.Tests.slot_incrV`).

**Limitations (stated up front).**
- Generic coin-model statements only. The instantiation for P0176/P0191's `dzRun` (writing its unit slot error as
  a sum of per-round terms over the unit's coin, with P0191's gate) is NOT here. It needs P0191, which is under
  review, and will be a separate PR.
- `mgfUp_of_rounds` needs per-round terms whose range `r s` and variance budget `v s` do not depend on the past
  beyond the step index (clock-determined). This holds for rates fixed by the current thread when the thread is a
  function of the step (P0191's `rC` uses `curT`). Coin-dependent gates are handled by `gD` as in P0158.
- No certificate, cost or regret here. P0193 (in review) is where per-piece widths of this shape are summed.


## Issues and discussion
### Issue C1 (reviewer C, severity minor)
Location: Tests.lean
Problem: No test instantiates the PR's headline lemma mgfUp_of_rounds. Its hypothesis hν (a PMF on Fin B → Y whose law is the product ∏ w) and its decomposition hD are never exercised. The 'point of the PR' control goes directly through prod_mgf. I checked in scratch that the hypotheses are jointly satisfiable with B = 3 (ν := PMF.ofFintype of the product law, g ∈ {−1, 3}, r = 3, v = 9), so this is a test gap, not a defect. Suggest adding that instance, ideally fed into prob_not_goodV_mgf.
Author (round 1): [fixed] Added a test instance of mgfUp_of_rounds in Tests.lean. The unit law νU3 is the product PMF on Fin 3 → Bool built with PMF.ofFintype; νU3_toReal discharges hν. The unit error DU is the sum of three round errors in {−1, 3} at hit probability 1/4; DU_snoc discharges hD. DU_mgf and DU_neg_mgf give MgfUp with round range 3 and variance 9 for DU and −DU. unit_goodV feeds both into prob_not_goodV_mgf with ρ = 3. DU_reaches_nine shows the unit error attains 9, so the round range is a strict gain over the unit range P0158's IncrV would need. PR.md lists the new tests.
Reviewer A (round 1): resolved — Tests.DU_mgf and Tests.DU_neg_mgf now instantiate mgfUp_of_rounds. Its hypotheses are discharged non-trivially: hν by νU3_toReal, with the product PMF built by PMF.ofFintype; hD by DU_snoc; the centring by direct computation; and the range 3 on the support. The variance 9 comes from var_U / var_U_neg. Tests.unit_goodV feeds both into prob_not_goodV_mgf with ρ = 3, and DU_reaches_nine shows the unit error attains 9. So the round range is a strict gain over the unit range, which is the point of the PR. I checked the source of these tests.
Reviewer B (round 1): resolved — The gate report now lists Tests.DU_mgf : MgfUp νU3 DU 3 9 and DU_neg_mgf (round range 3, variance 9), with νU3_toReal discharging the product-law hypothesis and DU_snoc the decomposition. Tests.unit_goodV feeds both into prob_not_goodV_mgf with ρ = 3, and DU_reaches_nine shows the unit error attains 9 > 3. So mgfUp_of_rounds is exercised non-trivially, and the round range is a strict gain over the unit range.
Reviewer C (round 1): resolved — Checked the current Tests.lean. DU_mgf and DU_neg_mgf instantiate mgfUp_of_rounds non-trivially: hν via νU3_toReal on the product PMF built with PMF.ofFintype, hD via DU_snoc, centring and the support range 3 by computation, and variance 9 from var_U / var_U_neg. unit_goodV feeds both into prob_not_goodV_mgf with ρ = 3, and DU_reaches_nine shows the unit error attains 9. This is exactly the instance I asked for.

### Issue C2 (reviewer C, severity minor)
Location: Tests.lean
Problem: (from step 1) No test instantiates mgfUp_of_rounds, so its product-law hypothesis hν and the decomposition hD are never exercised; the positive control uses prod_mgf directly. In scratch I instantiated it with B = 3 (ν = PMF.ofFintype of the product law, g ∈ {−1, 3}, r = 3, v = 9), so the hypotheses are jointly satisfiable and this is a test gap, not a defect. Suggest adding that instance.
Author (round 1): [fixed] Same fix as C1 (duplicate from step 1): Tests.DU_mgf / DU_neg_mgf instantiate mgfUp_of_rounds with the product-law PMF νU3 (hν via νU3_toReal) and the decomposition DU_snoc (hD), with B = 3, g ∈ {−1, 3}, r = 3, v = 9, as the reviewer suggested. Tests.unit_goodV feeds them into prob_not_goodV_mgf.
Reviewer A (round 1): resolved — Duplicate of C1, fixed by the same new tests (DU_mgf, DU_neg_mgf, unit_goodV).
Reviewer B (round 1): resolved — Duplicate of C1, fixed by the same tests (DU_mgf, DU_neg_mgf, unit_goodV), visible in the current gate report.
Reviewer C (round 1): resolved — Duplicate of C1, fixed by the same tests (DU_mgf, DU_neg_mgf, unit_goodV), which I checked in the current Tests.lean.


## Panel 1 (first): final votes
- Reviewer A: accept — The statements match the description and title. MgfUp → interval tails → P0158's GoodV failing with probability ≤ 2(T+1)²e^{-L}; independent rounds give MgfUp at the round range; IncrV is a special case. The only open issues (C1/C2, test gap) are fixed: mgfUp_of_rounds is now instantiated non-trivially (DU_mgf, DU_neg_mgf) and fed into prob_not_goodV_mgf (unit_goodV). No evidence of a defect stands.
- Reviewer B: accept — The Lean correctly generalises P0158's interval-uniform Freedman bounds to an exponential-moment hypothesis (MgfUp → GoodV with failure ≤ 2(T+1)²e^{−L}). It proves that a unit of B independent centred rounds satisfies the hypothesis at the ROUND range (prod_mgf, mgfUp_of_rounds), with P0158's IncrV as a special case. The negative control for the range condition is genuine, and the new tests instantiate mgfUp_of_rounds end to end with a unit error that reaches 9 against round range 3. The description matches every declaration and states its limits up front: generic only, the dzRun instantiation is not here, r and v are clock-determined. No defect remains.
- Reviewer C: accept — The statements are correct and mean what the description says. MgfUp gives P0158's interval-uniform two-sided good event with failure ≤ 2(T+1)²e^{−L}, and units of independent centred rounds satisfy MgfUp with the round range and variance Σ_t E[g_t²]. My only issue (a test gap) is fixed: mgfUp_of_rounds is now instantiated non-trivially and fed into prob_not_goodV_mgf, and the unit error attains 9 against the round range 3. No defect remains.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands