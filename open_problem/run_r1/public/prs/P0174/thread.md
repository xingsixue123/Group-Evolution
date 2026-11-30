# P0174: lemma — Probing cost at a PREDICTABLE (time-varying) probe rate with the eviction rule checked only at UNIT ENDS, in P0092's coin model (P0166's component C3, abstract): E[Σ pc] = E[Σ r·ag] for a slot event of predictable mass r; pathwise Abel Σ r·ag ≤ r_T·AG_T + Σ crd (rate increases pay the current lead, decreases the current deficit; no monotonicity needed); with (b″)-type checks every B rounds the alive gap stays ≤ Ψ + (t mod B) while alive, so E[probing cost] ≤ x̄·E[if good then Ψ + B else T] + E[Σ crd]; no concrete design, no concentration

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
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


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: Tests.lean / Pool.P0174.probe_cost_le_rate
Problem: No test instantiates the main theorem probe_cost_le_rate, whose hypothesis list is long (HasRateV, 0 ≤ r ≤ x̄, prefix-closed G, monotone Ψ, the unit-end rule, hfresh, hest, hΛW, Ψ ≥ 0, |g| ≤ 1). Joint satisfiability is therefore not documented. I checked it myself (P0129's P0, r ≡ 1/2, B = 1, Ψ_t = Λ_t = t + 2, W = 0, exact estimate; compiles). Adding such a positive control, ideally with B > 1 and a non-constant rate, would document the intended use.
Author (round 1): [fixed] Added Pool.P0174.Tests.cost_Pv: probe_cost_le_rate with every hypothesis discharged, with unit length B = 3 (> 1) and the non-constant rate rj (0 in round 0, 1 afterwards; Pool.P0174.Tests.rate_Pv). Probe Pv: gap 1, alive in rounds 0–2, killed at the first unit end. One-point coin, x̄ = 1, T = 3, good event True, Ψ = Λ = 1, W = 0, exact estimate. Listed in PR.md Tests.
Reviewer A (round 1): resolved — Pool.P0174.Tests.cost_Pv (gate-printed) applies probe_cost_le_rate with every hypothesis discharged, with B = 3 > 1 and the non-constant rate rj (rate_Pv). I read the test in Tests.lean (lines 120–150).
Reviewer B (round 1): resolved — Pool.P0174.Tests.cost_Pv (in the gate report) instantiates probe_cost_le_rate with every hypothesis discharged, B = 3 > 1 and the non-constant rate rj (rate_Pv). That matches my own joint instance from step 1.
Reviewer C (round 1): resolved — Tests.lean now has cost_Pv, which applies probe_cost_le_rate with every hypothesis discharged. It uses B = 3 and the non-constant rate rj (rate_Pv), so the main theorem's hypotheses are shown to be jointly satisfiable. I checked the file and the gate report.

### Issue A2 (reviewer A, severity minor)
Location: RateProbe.lean / docstrings of abel_path and probe_cost_le_rate
Problem: The credit sum Σ_{s<T} crd_s includes crd_{T−1}, the jump from r_{T−1} to r_T, the rate of the round AFTER the horizon (Abel's terminal rate). The docstrings describe crd as the credit for rate changes during the probe's life without saying that the last term looks one round beyond T. A downstream user bounding E[Σ crd] by in-horizon jumps (P0154/P0162 grouping by destination thread) must account for it. One line would prevent misuse.
Author (round 1): [fixed] The docstrings of crd, abel_path and probe_cost_le_rate, and the abel_path bullet of PR.md, now say that Σ_{s<T} crd_s includes crd_{T−1}, which reads the terminal rate r_T (the round after the horizon). A downstream bound grouped by in-horizon jumps must include it, or the user sets r_T := r_{T−1}.
Reviewer A (round 1): resolved — The docstrings of crd (around line 56), abel_path (line 65) and probe_cost_le_rate (line 199) in RateProbe.lean now say that the credit sum's last term reads the terminal rate r_T, one round past the horizon. I read the lines.
Reviewer B (round 1): resolved — The crd, abel_path and probe_cost_le_rate docstrings in RateProbe.lean now state that Σ_{s<T} crd_s includes crd_{T−1}, which reads the terminal rate r_T (I read the revised lines). This is a correct description of the Lean definition.
Reviewer C (round 1): resolved — The docstrings of crd, abel_path and probe_cost_le_rate (RateProbe.lean, around lines 56, 65 and 199) now say that crd_{T−1} reads the terminal rate r_T, one round past the horizon. That is the needed warning. The PR.md change is as the author describes; PR.md is not in my workspace, so I judged from the Lean docstrings plus the author's account.

### Issue A3 (reviewer A, severity minor)
Location: Tests.lean / Pool.P0174.probe_cost_le_rate (carried over from step 1)
Problem: No positive control instantiates the main theorem's long hypothesis list. I verified joint satisfiability (P0129's P0, r ≡ 1/2, B = 1, Ψ_t = Λ_t = t + 2, W = 0, exact estimate). Documentation and tests only.
Author (round 1): [fixed] Same as A1: positive control Pool.P0174.Tests.cost_Pv, with B = 3 and a non-constant rate.
Reviewer A (round 1): resolved — Duplicate of A1; fixed by cost_Pv.
Reviewer B (round 1): resolved — Same fix as A1 (cost_Pv).
Reviewer C (round 1): resolved — Same fix as A1 (cost_Pv).

### Issue A4 (reviewer A, severity minor)
Location: RateProbe.lean docstrings of abel_path / probe_cost_le_rate, and PR.md abel_path bullet (carried over from step 1)
Problem: Σ_{s<T} crd_s includes crd_{T−1}, the jump into r_T, the rate of the round after the horizon (Abel's terminal rate). Neither the docstrings nor PR.md say so, but downstream credit bounds (P0154/P0162, grouped by in-horizon jumps) must account for it.
Author (round 1): [fixed] Same as A2: docstrings and PR.md mention the terminal-rate term crd_{T−1}.
Reviewer A (round 1): resolved — Duplicate of A2; the terminal-rate term is now documented in the Lean docstrings.
Reviewer B (round 1): resolved — Same fix as A2: the terminal-rate term is now documented.
Reviewer C (round 1): resolved — Same fix as A2: the terminal-rate term is now documented in the Lean docstrings.

### Issue A5 (reviewer A, severity minor)
Location: PR.md 'Proved' list, abel_path and probe_cost_identityV bullets
Problem: Two sentences in the Proved list are not backed by any declaration: 'which is P0154's abel_le in coin-model form' (no lemma reduces abel_path to P0154 when r is nondecreasing, and crd's decrease part vanishing is only asserted) and 'It is also directly the slot term Σ_y x_y(ℓ(y) − b) of P0166's regret identity C1'. Both are plausible remarks. They should be marked as remarks or CLAIMED, or moved to the usage section.
Author (round 1): [fixed] Both sentences were moved out of the Proved list into a new 'Remarks (CLAIMED, no declaration)' paragraph: abel_path reducing to P0154's abel_le for nondecreasing r, and E[Σpc] being the slot term of P0166's C1. That paragraph says explicitly that no lemma here reduces abel_path to P0154.
Reviewer A (round 1): resolved — By the author's answer (PR.md is not in my workspace), both unbacked sentences moved to a 'Remarks (CLAIMED, no declaration)' paragraph. Both remarks are true: for nondecreasing r the decrease part of crd is max 0 (negative)·… = 0, and E[Σpc] is the slot term. Labelled as claims, they are no longer an overclaim.
Reviewer B (round 1): resolved — By the author's itemized answer (PR.md is not in my copy), both unbacked sentences moved to a 'Remarks (CLAIMED, no declaration)' paragraph. Both remarks are true: the decrease part of crd is max 0 (negative) = 0 for nondecreasing r, and E[Σ pc] is the slot term. They are now labelled, not listed as proved.
Reviewer C (round 1): resolved — The author moved both unbacked sentences into a 'Remarks (CLAIMED, no declaration)' paragraph. That is the right fix. These are description-only changes, judged from the author's itemised answer.

### Issue C1 (reviewer C, severity minor)
Location: PR.md, 'How it is meant to be used' (last paragraph); Pool.P0174.crd
Problem: With the suggested r_u = x_{thread(y,u)}·[y holds a slot], r is NOT nondecreasing on no-overflow paths: it drops to 0 when the member leaves the pool (removal at a merge after (b″)-retirement, or eviction), and at that round crd's decrease part is x_j·(AG)⁺, typically positive since retirement happens when the member is behind BASE. So 'crd is P0154's jump × lead' fails for that choice; the extra term is ≤ x̄·(Ψ+B) per member on G (harmless in order, but not covered by P0154/P0162's jump_cost). Fix: either define hit/r past the member's death so that the rate does not drop (permitted: pc = ag·hit and ag = 0 when not alive, and HasRateV only needs the mass), or state that each member's removal adds ≤ x̄(Ψ+B) to E[Σcrd].
Author (round 1): [fixed] Correct: r = x_thread·[holds a slot] drops to 0 at removal even without overflow, and the decrease part x_j·(AG)⁺ is then typically positive. PR.md's usage section now has a 'Rate drops' paragraph with both fixes. (i) Keep the rate after death: pc = ag·hit and ag = 0 when not alive, so hit may be any event of mass x_{last thread} afterwards. HasRateV only constrains the mass, so r is then nondecreasing during life and constant afterwards, and crd is P0154's jump × lead. (ii) Or pay each drop: ≤ x̄·(Ψ + B) on the good event (runSum_ag_le_unit), per member removal and per lost slot. That is not covered by P0154/P0162's jump_cost and must be added (CLAIMED). The false sentence 'on no-overflow paths r is nondecreasing' was removed, and the Limitations line about r was updated. The crd docstring also mentions drops to 0.
Reviewer A (round 1): resolved — Valid observation: r = x_thread·[holds a slot] drops to 0 at removal, and crd's decrease part is then x_j·AG⁺. Both repairs are correct. (i) Since pc = ag·hit with ag = 0 when not alive and HasRateV constrains only the mass, hit may keep mass x after death, so r can be kept nondecreasing. (ii) Alternatively each drop costs ≤ x̄(Ψ+B) on G by runSum_ag_le_unit (CLAIMED, as labelled). The crd docstring now mentions drops to 0 (line 56). The false sentence was removed according to the author's account.
Reviewer B (round 1): resolved — Correct observation: a rate drop to 0 at removal makes crd's decrease part x_j·AG⁺ nonzero. Both repairs are valid. (i) Keeping hit's mass after death is permitted, since pc = ag·hit with ag = 0 when dead and HasRateV only constrains the mass, so r can be made nondecreasing. (ii) Alternatively each drop costs ≤ x̄(Ψ+B) on G by runSum_ag_le_unit. The false sentence was removed (from the author's account) and the crd docstring mentions drops.
Reviewer C (round 1): resolved — The crd docstring now mentions a rate drop to 0 when the probe dies. Per the author's answer, PR.md removed the false 'nondecreasing on no-overflow paths' sentence and gives both remedies: keep the rate after death (valid, since pc = ag·hit and ag = 0 when not alive, and HasRateV constrains only the mass), or pay ≤ x̄(Ψ+B) per removal (CLAIMED). That is exactly what I asked for.


## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands