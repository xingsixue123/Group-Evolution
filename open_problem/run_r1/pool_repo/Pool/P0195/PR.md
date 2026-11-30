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
