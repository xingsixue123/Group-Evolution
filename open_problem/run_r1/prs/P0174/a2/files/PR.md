type: lemma
title: Probing cost at a PREDICTABLE (time-varying) probe rate with the eviction rule checked only at UNIT ENDS, in P0092's coin model (P0166's component C3, abstract): E[Σ pc] = E[Σ r·ag] for a slot event of predictable mass r; pathwise Abel Σ r·ag ≤ r_T·AG_T + Σ crd (rate increases pay the current lead, decreases the current deficit; no monotonicity needed); with (b″)-type checks every B rounds the alive gap stays ≤ Ψ + (t mod B) while alive, so E[probing cost] ≤ x̄·E[if good then Ψ + B else T] + E[Σ crd]; no concrete design, no concentration
tags: probes, rates, coin-model, upper-bound
depends: P0129, P0092, P0154, P0166, P0150

**Limitations up front.**
- **Abstract.** This PR states no concrete design. The probe's alive status, its gap `g`, the slot event `hit`, the
  rate `r` and the estimate `est` are arbitrary predictable data, as in P0129. Whoever applies it to Design Z must
  prove `HasRateV` for that design's slot events. For P0166's process `r` should be `x_{thread}` during membership,
  kept constant after the member leaves (see "Rate drops" below).
- **The good event's probability is not bounded here.** Concentration of `est` enters only through `x̄·T·P(not good)`.
  Tools for it: P0139, P0158.
- **The credit term `E[Σ crd]` is left as an expectation of a pathwise sum.** Its pathwise bound is P0154's/P0162's
  `jump_cost`/`credit`, applied to every path. That step needs ALG's interval guarantee against BASE and a multiplicity
  bound, and it is NOT composed here.
- One probe at a time. A bound for all members is the sum (linearity); the counts are not here.

**Why.** P0166 §1.1 and C3 ask for P0129's probing-cost bound in two new forms:
- (i) clock-determined, thread-dependent rates `x_j` (P0150 §1), so the slot event's mass is not a constant;
- (ii) rule (b″) evaluated only at unit ends (units of `B = B_min` rounds), which costs `+B` in the stopped gap.

P0154 gives the Abel/credit inequality for deterministic real sequences. This PR proves the coin-model side and
composes them pathwise.

**Proved (module `Pool.P0174.RateProbe`).** Notation is P0129's: `ag` is the gap on alive rounds, `pc` the gap on
alive rounds whose coin hits, and `expect` the expectation over i.i.d. coins with law `ν`.
- `Pool.P0174.HasRateV ν P r`: the slot event of round `s` has `ν`-mass `r s ω'` after the past `ω'`. This is a
  predictable rate. P0129's `HasRate` is the case of a constant `r`.
- **`Pool.P0174.probe_cost_identityV`**: under `HasRateV`, `E[Σ_{s<T} pc] = E[Σ_{s<T} rag]`, where
  `Pool.P0174.rag s ω = r s (past)·ag s ω`. This is the time-varying form of P0129's identity.
- **`Pool.P0174.abel_path`** (pathwise, every `r`, no monotonicity):
  `Σ_{s<t} rag ≤ r_t·AG_t + Σ_{s<t} crd_s`, where `AG = runSum ag` and
  `Pool.P0174.crd s ω = (r_{s+1} − r_s)⁺·(−AG_{s+1})⁺ + (r_s − r_{s+1})⁺·(AG_{s+1})⁺`.
  The sum `Σ_{s<t} crd_s` includes `crd_{t−1}`, which reads `r_t`, the rate of the round **after** the last summed
  round (Abel's terminal rate). A downstream credit bound grouped by in-horizon jumps must include this term (or the
  user sets `r_t := r_{t−1}` there).
- `Pool.P0174.mod_succ_of_ne`: `(t+1) % B ≠ 0 → (t+1) % B = t % B + 1`, for `B > 0`.
- **`Pool.P0174.halive_unit`**: rounds are grouped in units of `B ≥ 1` rounds. Assume:
  - the probe stays alive after a round `t` with `(t+1) % B = 0` only if `est t < Λ t` (rule checked at unit ends);
  - entering probes are fresh (P0129's `hfresh`);
  - on the prefix-closed good event `G`, the true alive gap is `≤ est + W`;
  - `Λ + W ≤ Ψ`, with `Ψ ≥ 0` nondecreasing along extensions;
  - per-round gaps are `≤ 1`.

  Then on `G` the alive gap is `≤ Ψ + (t % B)` while the probe is alive. For `B = 1`, `t % B = 0`, so the conclusion is the one of P0129's `halive_of_rule`.
- **`Pool.P0174.runSum_ag_le_unit`**: on `G` the alive gap is `≤ Ψ + B` at every time. It uses P0129's
  `runSum_ag_le` with `Ψ + (B − 1)`.
- **`Pool.P0174.probe_cost_le_rate`**: under `HasRateV` with `0 ≤ r ≤ x̄`, two-sided gaps `|g| ≤ 1` and the
  hypotheses of `runSum_ag_le_unit`:
  `E[Σ_{s<T} pc] ≤ x̄·E[if G_T then Ψ_T + B else T] + E[Σ_{s<T} crd]`.

**Tests (module `Pool.P0174.Tests`).**
- Rate jump, probe `Pj` (one-point coin; gap `−1` then `+1`; rate `0` then `1`):
  - `Pool.P0174.Tests.rate_Pj`: its `HasRateV`;
  - `rag_Pj = 1` and `final_Pj = 0`;
  - **negative control `abel_needs_credit`**: Abel without the credit term fails (`1 ≤ 0` is false);
  - `credit_Pj = 1` and `abel_Pj_tight`: `abel_path` holds with equality here.
- Unit-end checks, probe `Pu` (gap `1` per round, `B = 3`, `Λ = Ψ = 1`, `W = 0`, exact estimate, killed at the first
  unit end):
  - `halive_Pu` instantiates `halive_unit`;
  - **negative control `unit_gap_exceeds`**: at `t = 2` the probe is alive with alive gap `2 > Ψ`, so P0129's
    per-round conclusion `≤ Ψ` does not hold for unit-end checks. The `t % B` term is needed.
- `rate_P0V`: P0129's fair-coin probe `P0` satisfies `HasRateV` with the constant rate `1/2`.
- **Positive control for the main theorem** `Pool.P0174.Tests.cost_Pv`: `probe_cost_le_rate` instantiated with every
  hypothesis discharged, with unit length `B = 3` and the non-constant rate `rj` (`0` in round 0, `1` afterwards)
  (`Pool.P0174.Tests.rate_Pv`): probe `Pv` (gap 1, alive in rounds 0–2, killed at the first unit end), one-point coin,
  `x̄ = 1`, `T = 3`, good event `True`, `Ψ = Λ = 1`, `W = 0`, exact estimate.

**Remarks (CLAIMED, no declaration).**
- When `r` is nondecreasing on a path, only the first part of `crd` (rate jump × lead) is nonzero; this is P0154's
  `abel_le` in coin-model form. No lemma here reduces `abel_path` to P0154.
- With `g` the gap against BASE's policy, `E[Σ pc]` is the slot term `Σ_y x_y(ℓ(y) − b)` of P0166's identity C1.

**How it is meant to be used (CLAIMED, not proved here).** For a Design-Z member `y` in P0166's process:
- `g_u = ℓ_u(y) − ⟨b_u, ℓ_u⟩` (gap against BASE's policy, `|g| ≤ 1`);
- `alive` = "member and not retired";
- `hit` = "the round coin is `slot (j,k)` and `y` holds slot `k` of its current thread `j`";
- `r_u = x_{thread(y,u)}` while `y` is a member, and **kept at its last value after `y` leaves** (see below);
- `est` = slot estimate minus `B̂` since entry;
- `B = B_min`;
- `Λ = Λ_y` and `W` = the widths of P0158.

The first term gives P0150's probing row with P0166 §1.1's `+x_j·B_min`.

**Rate drops (review issue C1).** The choice `r_u = x_{thread}·[y holds a slot]` is NOT nondecreasing even without
overflow: it drops to `0` when `y` leaves the pool (removal at a merge after retirement, or eviction), and then `crd`'s
decrease part `x_j·(AG)⁺` is typically positive (retirement happens when `y` is behind BASE). Two ways to handle it:
- **Keep the rate after death.** `pc = ag·hit` and `ag = 0` once `y` is not alive, so `hit` may be any event of mass
  `x_{last thread}` after `y` leaves (e.g. its former slot) without changing the probing cost; `HasRateV` only
  constrains the mass. Then on no-overflow paths `r` is nondecreasing during life and constant afterwards, and `crd`
  is P0154's jump × lead.
- **Or pay the drop.** Each drop is one decrease term `≤ x̄·(AG)⁺ ≤ x̄·(Ψ + B)` on the good event
  (`runSum_ag_le_unit`), i.e. `≤ x̄·(Ψ + B)` per member removal (and per lost slot on overflow paths). This is not
  covered by P0154/P0162's `jump_cost` and must be added separately. (CLAIMED; no declaration combines these.)

🤖 Generated with [Claude Code](https://claude.com/claude-code)
