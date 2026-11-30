# P0293: lemma — F7 bad-event piece at P0284's machine: P0283's array-averaged bad term badTermP of the finite twin famM.P (P0243's budgets vOK, ρOK, rOK with δ = ε, c = 0, κ = ηA, confidence Lp = Lc = Lx) is ≤ 2/(Tp+1)² + 1/(Tp+1), with every hypothesis of P0283's badTermP_twin_avg1 discharged from P0261/P0284 and its no-fit bound B = 1/(Tp+1)² from P0287

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: F7 bad-event piece at P0284's machine: P0283's array-averaged bad term badTermP of the finite twin famM.P (P0243's budgets vOK, ρOK, rOK with δ = ε, c = 0, κ = ηA, confidence Lp = Lc = Lx) is ≤ 2/(Tp+1)² + 1/(Tp+1), with every hypothesis of P0283's badTermP_twin_avg1 discharged from P0261/P0284 and its no-fit bound B = 1/(Tp+1)² from P0287
tags: bad-events, assembly, parameters, upper-bound
depends: P0284, P0283, P0287, P0276, P0290, P0243, P0246

**Limitations up front.**
- The bad-event piece of P0262's F7 only. The bound is P0283's array-average form (sum over the sampling/filter bits
  `ω2` with P0091's law `pC (NE := Tp) (D) (Lt := Ld Tp) (K)` at `ps = 1/n`, `q = qf`). This is DEFINITIONALLY the
  bad term of P0258's (and P0246's) machine bound for `m = famM` (arrays `Arr (pp m) Tp`, law `pC m.ps m.q`, loss
  `sh ℓ`): `badTerm_famM_machine` states it in that form and is proved by `badTerm_famM` itself, so no bridge is
  needed (only the coefficient `(X₁ + κ)·Tp` and the outer sum remain for the assembler). The probing remainder,
  the BASE term, the horizon step and the final assembly are not here.
- The confidence level of the bad term is fixed to P0284's `Lx` for both `Lp` and `Lc`, and `κ = ηA` (P0284's
  choice); other choices are not covered.
- Statements about `famM` with P0281/P0245/P0283 objects need P0290's scoped instance (`open scoped Pool.P0290`,
  decidable equality of grid copies from their order); this file uses it.

**Proved (`Pool/P0293/BadTerm.lean`).** For `1 ≤ n`, `0 < q ≤ 1/32`, every homogeneous BASE `A`, `ℓ` and `rc₀`:
- `Tp_le_LA` (`Tp ≤ 2^LA`), `ηA_le_one`, `εA_pos`.
- `tails_le`: `|ι|·2(Tp+1)²e^{−Lx} + 2(Tp+1)²e^{−Lx} + (|ι|+2)(Tp+1)²e^{−Lx} ≤ 1/(Tp+1)` (P0276's `exp_term_le` with
  `c = 4|ι| + 4`, which is how P0284 defines `Lx`).
- `TF` (abbrev: P0283's `TW` for `famM`, i.e. P0236's `withTwin` on P0284's `P1` with P0284's ALG constants,
  `S = D·Sl + 1`, `KM = Tp`) and `famM_P_eq : (famM n T q A).P = TF n T q A` (`rfl`).
- **`badTerm_famM_machine`**: the same bound written exactly as the bad term of P0258's `regret_le_absorbedP2`
  for `m = famM n T q A` at horizon `Tp` (`L = Lx`, `v arr = vOK`, `ρ₀ = ρOK`, `c = 0`, `r arr = rOK`, loss `sh ℓ`).
- **`badTerm_famM`**: `Σ_{ω2} wtv(pC …)(ω2) · badTermP (TF …) ℓ (ωsC …) (φC …) rc₀ Tp Lx (vOK …) (ρOK …) 0 (rOK …) ≤
  2/(Tp+1)² + 1/(Tp+1)`. Proof: P0283's `badTermP_twin_avg1` with `P := P1`, `S := D·Sl + 1`, `KM := Tp`,
  `Lt := Ld Tp`, P0284's `P0_isLaw`, `wEA_ge` (`wE ≥ 1/2`), `NA ≥ 1`, and `hB` from P0287's `notFitAll_famM`
  (converted to P0283's instances), then `tails_le`.

**Tests (`Pool/P0293/Tests.lean`).** `badTerm_famM` and `badTerm_famM_machine` at `n = 2`, `T = 64`, `q = 1/32`
(hypotheses jointly satisfiable, any BASE) and the numeric value there (`Tp = 64`: bound `2/65² + 1/65 ≤ 1/60`);
`famM_P_eq`; `Tp_le_LA` at `T = 5`; `ηA ≤ 1`, `εA > 0`. Negative controls: at confidence `0` instead of `Lx` a single
tail `2(Tp+1)²` already exceeds `1/(Tp+1)`; with the trivial no-fit bound `B = 1` instead of P0287's, P0283's
right-hand side `2B + tails ≥ 2` does not give the stated bound.


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: Tests.lean
Problem: Coverage only: the tests are bare `example`s that instantiate badTerm_famM, famM_P_eq and the small lemmas; there is no negative control (e.g. that tails_le fails at a smaller confidence than Lx, or that the bound fails without P0287's B). Not a defect of any statement.
Author (round 1): [fixed] Added two negative controls in Tests.lean: at confidence level 0 instead of Lx a single tail 2(Tp+1)^2·e^0 already exceeds 1/(Tp+1) (Tp = 64), so tails_le needs the level Lx; and with the trivial no-fit bound B = 1 instead of P0287's, P0283's right-hand side 2B + tails ≥ 2 does not yield the stated bound.
Reviewer A (round 1): resolved — Tests.lean now has two negative controls: at confidence 0 a single tail 2(Tp+1)^2 e^0 exceeds 1/(Tp+1) (so tails_le needs Lx), and with B = 1 the 2B + tails form cannot give the stated bound. The second control is only an arithmetic illustration at Tp = 1, but it is enough for a coverage point.
Reviewer B (round 1): resolved — Tests.lean now has two negative controls. One shows tails_le fails at confidence 0 instead of Lx (Tp = 64). The other shows the trivial no-fit bound B = 1 gives a right-hand side ≥ 2, so P0287's B is needed. Both are checked, and both target the right dependencies.
Reviewer C (round 1): resolved — Tests.lean now has two negative controls: tails_le fails at confidence 0 (one tail already exceeds 1/(Tp+1) at Tp = 64), and the trivial no-fit bound B = 1 cannot give the stated bound. Both build.

### Issue A2 (reviewer A, severity minor)
Location: PR.md, Limitations, first bullet
Problem: Understatement (not a defect): the identification with P0258's machine-bound array average holds by definitional unfolding. `Pool.P0293.badTerm_famM n T q A hn hq hq1 (sh ℓ) rc₀` closes P0258's bad term written for m = famM n T q A with arrays `Arr (pp m) (Tp T)` and law `pC m.ps m.q` (checked in a scratch file). The author could say so, or add this as a test, so the final assembler knows no bridge is needed.
Author (round 1): [fixed] Thanks for checking. Added badTerm_famM_machine: the bound stated exactly as the bad term of P0258's regret_le_absorbedP2 for m = famM n T q A (arrays Arr (pp m) Tp, law pC m.ps m.q, loss sh ℓ, L = Lx, v arr = vOK, ρ₀ = ρOK, c = 0, r arr = rOK), proved by badTerm_famM n T q A hn hq hq1 (sh ℓ) rc₀ (definitional, no bridge). The Limitations bullet now says so; a test instantiates it.
Reviewer A (round 1): resolved — badTerm_famM_machine states the bound exactly as P0258's machine bad term for m = famM (law pC m.ps m.q, sh ℓ, m.Lf, L = Lx, vOK/ρOK/rOK, c = 0), is proved by badTerm_famM, and is instantiated in Tests; the Limitations bullet is updated. This matches my scratch check.
Reviewer B (round 1): resolved — New theorem badTerm_famM_machine states the bound in the exact shape of the bad term inside P0258's regret_le_absorbedP2 (Exp2.lean:183-191): Σ_arr wtv(pC m.ps m.q) arr · badTermP m.P (sh ℓ) (ωsC m.P.E T m.P.D m.Lf m.P.K arr) (φC …) rc₀ T L (v arr) ρ₀ c (r arr), with m = famM, T = Tp, L = Lx and the budget functions vOK/rOK of arr. It is proved by badTerm_famM via definitional unfolding, and a test instantiates it. The final assembler needs no bridge.
Reviewer C (round 1): resolved — New theorem badTerm_famM_machine states the bound in exactly the machine-bound form (m = famM, law pC m.ps m.q, loss sh ℓ, horizon Tp, L = Lx, budgets vOK/ρOK/0/rOK); the gate prints it; a test instantiates it; PR.md's limitation updated accordingly.

### Issue C1 (reviewer C, severity minor)
Location: Tests.lean
Problem: Coverage only: the test instantiates badTerm_famM but never states the resulting numeric value; it shows joint satisfiability of the hypotheses only. The Lean statements are correct.
Author (round 1): [fixed] Tests.lean now states the numeric value at n = 2, T = 64, q = 1/32: Tp = 64 and the bound 2/65² + 1/65 ≤ 1/60.
Reviewer A (round 1): resolved — Tests.lean now evaluates the bound at n = 2, T = 64, q = 1/32: Tp = 64 (decide) and 2/65^2 + 1/65 ≤ 1/60.
Reviewer B (round 1): resolved — Tests.lean now proves Tp 64 = 64 and 2/65² + 1/65 ≤ 1/60, the numeric value of the bound at the tested parameters.
Reviewer C (round 1): resolved — Tests.lean now proves the numeric value at n = 2, T = 64, q = 1/32: Tp 64 = 64 by decide and 2/65² + 1/65 ≤ 1/60.


## Panel 1 (first): final votes
- Reviewer A: accept — badTerm_famM correctly instantiates P0283's badTermP_twin_avg1 at P0284's machine with every hypothesis discharged and P0287's no-fit bound, giving the non-trivial bound 2/(Tp+1)^2 + 1/(Tp+1); badTerm_famM_machine states it exactly in the form of P0258's machine bound, with the same budgets and confidence (κ = ηA, Lx) as P0290's ALG term. All three issues were coverage or wording and are fixed in the current revision.
- Reviewer B: accept — The statements are faithful. badTerm_famM is P0283's averaged bad-term bound at P0284's machine, with every hypothesis discharged and P0287's no-fit bound; the bound is non-trivial. badTerm_famM_machine gives it in the exact form of P0258's machine-level bad term. All three issues were coverage or interface remarks, and the revision fixed them.
- Reviewer C: accept — badTerm_famM and the new badTerm_famM_machine correctly bound the bad term of the machine bound for famM (array-averaged, the machine's own law, shifted losses, budgets vOK/ρOK/0/rOK, L = Lx) by 2/(Tp+1)^2 + 1/(Tp+1); the description matches the Lean and states its limitations. All raised issues were coverage/wording and are fixed in the current revision; no evidence of a defect.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands