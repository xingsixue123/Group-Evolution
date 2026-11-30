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
