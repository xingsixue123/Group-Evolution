# P0175: lemma — Probing cost at a predictable nondecreasing rate (P0166's C3, stochastic part; P0129 for rates that follow the current thread): E[Σ pc] = E[Σ_s x_s·ag_s] for any slot event of predictable mass x_s, and pathwise (Abel on coin paths) Σ x_s·ag_s ≤ x_last·G_T + Σ_s (x_s − x_{s−1})·(−G_s)⁺, hence E[cost] ≤ E[x_last·(Ψ+1 on the good event, T off it) + credit]; the credit term is P0154/P0162's input, not bounded here

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: Probing cost at a predictable nondecreasing rate (P0166's C3, stochastic part; P0129 for rates that follow the current thread): E[Σ pc] = E[Σ_s x_s·ag_s] for any slot event of predictable mass x_s, and pathwise (Abel on coin paths) Σ x_s·ag_s ≤ x_last·G_T + Σ_s (x_s − x_{s−1})·(−G_s)⁺, hence E[cost] ≤ E[x_last·(Ψ+1 on the good event, T off it) + credit]; the credit term is P0154/P0162's input, not bounded here
tags: probes, rates, upper-bound, credit
depends: P0129, P0154, P0150, P0166

**Limitations first.**
- What it does: extends P0129 (constant rate) to predictable rates, and proves Abel summation along coin paths.
- Not done here:
  - bounding the credit term. That is P0154/P0162's deterministic credit lemmas, which need ALG's interval
    guarantees against actual members, composed per path;
  - the good event's probability;
  - any concrete design.
- In particular, P0166's C3 is not closed. What remains: compose `probe_cost_leP` with P0162 per path, and supply
  unit-end checks inside `Ψ` (the `+B_min` of (b″) at unit ends).

**Why.** P0150 §1 lets the probe rate follow the member's current thread (nondecreasing, clock-determined), and
P0166's roadmap lists C3 as "probing cost per member at clock-determined rates, with credit … open: `HasRate` with
clock-determined x_t". P0129's identity needs a constant rate. With a varying rate, the cost is no longer
x·(alive gap). The Abel form splits it into the final rate times the final gap (P0129's term), plus P0150 §3's credit
at the rate jumps.

**Proved** (`Pool/P0175/ProbeRate.lean`, P0092/P0129's coin model).
- `Pool.P0175.HasRateP ν P x`: for every round s and past ω', the slot event's ν-mass is `x s ω'`.
  `Pool.P0175.HasRate.toP` embeds P0129's constant rate. `Pool.P0175.HasRateP.nonneg` gives x ≥ 0.
- `Pool.P0175.probe_cost_identityP`: `expect ν T (runSum (pc P) T) = expect ν T (runSum (rag P x) T)`, with
  `rag P x s ω = x s (Fin.init ω) · ag P s ω`.
- `Pool.P0175.runSum_rag_le`: if `Pool.P0175.Mono x` (x nondecreasing along every extension of the past), then for
  every path `runSum (rag P x) T ω ≤ xl x T ω · runSum (ag P) T ω + runSum (credit P x) T ω`, where
  - `xl x T ω` is the rate of round T−1;
  - `credit P x s ω = (x_s − x_{s−1}) · max 0 (−G_s)` and `G_s = runSum (ag P) s`.
  The proof is by induction on the path, in the same way as P0154's `abel_le`.
- `Pool.P0175.probe_cost_leP`: under P0129's hypotheses for `probe_cost_le` (prefix-closed good event Gd,
  nondecreasing Ψ, alive gap ≤ Ψ while alive on Gd, |g| ≤ 1), plus `HasRateP` and `Mono`:
  `E[Σ pc] ≤ E[xl·(if Gd then Ψ + 1 else T) + Σ credit]`. Here `xl x T ω` is the rate at the last round T−1 of
  the path, not the rate at the probe's death (the docstring says so).
- Remark (design use, CLAIMED): the dead probe's slot event is an analysis object, and its cost is 0. So the rate may
  be frozen at death, and then `xl` is the rate at death, as P0150 §3 wants.

**Tests** (`Pool/P0175/Tests.lean`).
- `cost_P3`: always alive, gap 1, clock rate 0, 1/2, 1/2, … The exact expected cost is (T−1)/2.
- Negative control `cost_P3_ne_const`: the constant-rate formula with the final rate fails at T = 1.
- `credit_needed`: one round ahead (gap −1) at rate 0, then one round behind at rate 1/2. On every path the rated gap
  is 1/2, the final-rate term is 0 and the credit is 1/2. So the credit term is necessary, and the bound is attained.
- `probe_cost_leP_P3` (positive control): `probe_cost_leP` applies on `P3` with good event `True` and `Ψ t = t`, so
  its hypotheses are jointly satisfiable.

🤖 Generated with [Claude Code](https://claude.com/claude-code)


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: Tests.lean / Pool.P0175.probe_cost_leP
Problem: No test instantiates probe_cost_leP, the main expected-cost bound, so its seven hypotheses (HasRateP, Mono, prefix-closed Gd, monotone Ψ, Ψ0, halive, |g| ≤ 1) are not shown jointly satisfiable within the PR. They are: I instantiated it on P3 with Gd = True and Ψ t = t. Adding that example would close this.
Author (round 1): [fixed] Added Pool.P0175.Tests.probe_cost_leP_P3: probe_cost_leP instantiated on P3 with good event True and Ψ t = t (helper runSum_ag_P3: the alive gap of P3 is t). All seven hypotheses are discharged, so they are jointly satisfiable. Listed in Tests.lean's docstring and in PR.md.
Reviewer A (round 1): resolved — Tests.probe_cost_leP_P3 (in the gate report) applies probe_cost_leP to P3 with Gd = True and Ψ t = t, discharging all hypotheses; joint satisfiability is now shown in the PR.
Reviewer B (round 1): resolved — Tests.probe_cost_leP_P3 (in the gate report) applies probe_cost_leP to P3 with Gd = True and Ψ t = t, discharging all hypotheses (HasRateP via rate_P3, Mono via mono_x3, prefix-closed and monotone conditions, halive via runSum_ag_P3, |g| ≤ 1). The hypotheses are jointly satisfiable.
Reviewer C (round 1): resolved — Tests.probe_cost_leP_P3 (Tests.lean l.94-100) applies probe_cost_leP to P3 with Gd = True and Ψ t = t. It discharges HasRateP (rate_P3), Mono (mono_x3), the prefix and monotonicity conditions, halive (runSum_ag_P3) and |g| ≤ 1. The hypotheses are therefore jointly satisfiable.

### Issue A2 (reviewer A, severity minor)
Location: ProbeRate.lean / probe_cost_leP (factor xl x T ω)
Problem: The final-rate factor is the rate at round T−1 on the path, not the rate at the probe's death. The intended use ('x_last is the rate at death') needs the rate to be frozen once the probe dies, which the module doc states only informally. A one-line remark in the theorem's docstring, or a corollary for rates that are constant on dead rounds, would make the intended reading explicit.
Author (round 1): [fixed] probe_cost_leP's docstring and PR.md now say that `xl x T ω` is the rate at the last round T−1 of the path, not at the probe's death, and that the two agree only for rates frozen once the probe is dead (an analysis choice, since a dead probe's slot event costs nothing). The Lean statement is unchanged.
Reviewer A (round 1): resolved — probe_cost_leP's docstring (ProbeRate.lean, around line 120) now says xl x T ω is the rate at round T−1 and equals the rate at death only for rates frozen once the probe is dead. That matches the unchanged Lean, and the intended reading is explicit.
Reviewer B (round 1): resolved — probe_cost_leP's docstring (ProbeRate.lean, around line 120) and PR.md now state that xl x T ω is the rate at round T−1 of the path, and that it equals the rate at death only for rates frozen once the probe is dead. This matches the Lean, which is unchanged and correct as stated.
Reviewer C (round 1): resolved — probe_cost_leP's docstring (ProbeRate.lean l.119-120) now says that xl x T ω is the rate at round T−1, and that it equals the rate at death only for rates frozen once the probe is dead. That is accurate for the unchanged Lean, and PR.md says the same.

### Issue A3 (reviewer A, severity minor)
Location: Tests.lean / Pool.P0175.probe_cost_leP
Problem: (From step 1.) The main expected-cost bound is not instantiated in the PR's tests, so joint satisfiability of its hypotheses is not shown in the PR. It does hold (I instantiated it on P3 with Gd = True, Ψ t = t). Test-coverage point only.
Author (round 1): [fixed] Same as A1: probe_cost_leP_P3 instantiates the main bound in the PR's tests.
Reviewer A (round 1): resolved — Duplicate of A1, closed by the same test probe_cost_leP_P3.
Reviewer B (round 1): resolved — Same fix as A1: the main bound is instantiated in Tests.lean by probe_cost_leP_P3.
Reviewer C (round 1): resolved — Duplicate of A1; the same test probe_cost_leP_P3 closes it.


## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands