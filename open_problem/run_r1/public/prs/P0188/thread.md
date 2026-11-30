# P0188: lemma — P0166's C1 identity summed over rounds and round coins (sampling/filter coins fixed) for P0181's process (first step of C9): E[Σ_{u<T} loss_u] − Σ_{u<T} ℓ_u(i) = Σ_{u<T} E[(nE/S)(aPol_u − ℓ_u(i)) + (1/S)·Σ_y slotPart_u(y) + (nSB/S)(bPol_u − ℓ_u(i))] for every comparator arm i, under the product coin law (redrawing one round coin does not change expectations); no bound on any of the three terms

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: P0166's C1 identity summed over rounds and round coins (sampling/filter coins fixed) for P0181's process (first step of C9): E[Σ_{u<T} loss_u] − Σ_{u<T} ℓ_u(i) = Σ_{u<T} E[(nE/S)(aPol_u − ℓ_u(i)) + (1/S)·Σ_y slotPart_u(y) + (nSB/S)(bPol_u − ℓ_u(i))] for every comparator arm i, under the product coin law (redrawing one round coin does not change expectations); no bound on any of the three terms
tags: assembly, coin-model, upper-bound, design-z
depends: P0181, P0134, P0070, P0092

**Limitations first.**
- **An identity, not a bound.** The three terms (ALG's policy regret with weight nE/S = 1 − q − q_B, the slot
  (probing) term, BASE's policy regret with weight nSB/S = q + q_B) are NOT bounded here. The rest of C9 has to bound
  each of them: the walk (P0135/P0153/P0184) with certificates (P0148/P0160) and bad counts for ALG's term, probing
  cost (P0174/P0175) for the slot term, and P0067/P0055 through the C2 bridge for BASE's term.
- **Only the ROUND coins are averaged.** `Ex` averages the round coins (position, ALG's draw coin, BASE's action and
  update coins). P0181's sampling coins `ωs` and filter coins `φ` are fixed parameters of every statement
  (`regret_split`, `Ex_loss_eq`, `condLoss_sub`), so the identity holds conditionally on them, for every value.
  Averaging over their law (P0091/P0164/P0170's coin law) then follows by linearity but is not done here.
- **The comparator is a fixed arm `i`**, and the identity holds for each `i` separately. The regret against the best
  arm follows by taking `i` the best arm of the loss sequence.
- It is stated for P0181's `Par`, with P0181's limitations: unit-independent layout (no thread-dependent rates), BASE
  run with its round-0 rules (homogeneous BASE intended), abstract ALG.
- `Ex P rc0 T F` evaluates `F` on the coin sequence extended by a fixed coin `rc0` after round `T`. Round-`u` losses
  for `u < T` do not depend on `rc0` (P0181's causality). The statements do not need that, because they only
  involve rounds `u < T` through `Ex_loss_eq`.
- The weight is P0070's `wR (wR P)`, the product of P0181's round-coin weights. This is the law of i.i.d. round coins
  in P0092's coin representation. A bridge to a P0001 machine's `expLoss` (C10) is not done here.

**Why.** P0181 (merged) proved P0166's C1 per round: `condLoss_eq`, the expected loss of round `u` given the earlier
coins, as an average of position values. Its PR text says "the rearrangement and its summation over rounds and coins
are left to C9" and "summing `condLoss` over prefixes with these weights is C9's job". This PR does exactly that. The
regret of the process over horizon `T` then splits into P0166's three terms, which the rest of C9 bounds.

**`Pool/P0188/Sum.lean`** (namespace `Pool.P0188`; throughout `0 < P.S`, `0 < P.N`)
- `wR_nonneg`, `sum_wR` (round weights sum to 1), `sum_wRT` (product weights over `Fin T → RC P` sum to 1).
- `extW P rc0 ω`: the coin vector `ω : Fin T → RC P` extended by `rc0`. `extW_update` commutes it with
  `Function.update`.
- `Ex P rc0 T F := Σ_ω wR(ω)·F(extW ω)`. `Ex_const`, `Ex_add`, `Ex_sub`, `Ex_sum`: it is linear and normalized.
- `resample_le`, **`sum_wR_resample`**: `Σ_ω wR(ω)·G ω = Σ_ω wR(ω)·Σ_z wR z·G(update ω a z)`. P0134's
  `sum_wR_coord` is applied in both directions.
- `lossAt P ℓ ωs φ ω u`: the realized loss `ℓ_u(play u)` of the process.
- `condLoss_update`: P0181's `condLoss` at round `u` does not read round `u`'s coin.
- **`Ex_loss_eq`**: for `u < T`, `Ex[lossAt · u] = Ex[condLoss · u]`.
- `slotPart y` (`posVal y − bPol` on slot positions, `0` elsewhere), `nSB` (#slot-or-BASE positions), `nE`
  (#exploitation positions), `nSB_add_nE` (`nSB + nE = S`, without the disjointness field), `posVal_split`.
- **`condLoss_sub`** (pointwise in the coins): `condLoss − c = (nE/S)(aPol − c) + (1/S)Σ_y slotPart y + (nSB/S)(bPol − c)`
  for every real `c`.
- **`regret_split`**: for every horizon `T` and comparator arm `i`,
  `Ex[Σ_{u<T} lossAt u] − Σ_{u<T} ℓ_u(i) = Σ_{u<T} Ex[(nE/S)(aPol u − ℓ_u(i)) + (1/S)Σ_y slotPart u y + (nSB/S)(bPol u − ℓ_u(i))]`.

**Tests (`Pool/P0188/Tests.lean`), on P0181's test instances.**
- `nSB_base`, `nE_exp`: the weights in the all-BASE and the all-exploitation instance.
- `regret_base_arm1` (positive control of `regret_split`): BASE always pulls arm 1 and the only position is a BASE
  position, so the expected loss over every horizon equals arm 1's loss: the regret against arm 1 is exactly `0`.
- On P0181's occupied-slot instance `parO` (one slot position holding copy 0 with arm 0, BASE pulling arm 1):
  - `nSB_parO`: weights `nSB = 1`, `nE = 0`;
  - `slotPart_parO` (positive control of the slot term): at round 0 the slot part is `ℓ₀(0) − ℓ₀(1)`;
  - `condLoss_sub_parO`: `condLoss_sub` at round 0 against arm 1. The whole excess loss is the slot term;
  - an example loss sequence (arm 0 loses at round 0, arm 1 does not) where the slot part is exactly `1 ≠ 0`.


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: Tests.lean (regret_base_arm1, nSB_base, nE_exp)
Problem: The tests only use P0181's single-position instances without slot positions, where slotPart ≡ 0 and one of the weights nE/nSB is 0. The slot term, which is the part of the decomposition specific to Design Z, is never exercised on an instance where it is non-zero. A positive control on P0181's occupied-slot instance parO (where slotPart at round 0 is ℓ₀(0) − ℓ₀(1), checked in my scratch) would show the definitions behave as intended. The theorems are correct, so this is a coverage gap, not a defect.
Author (round 1): [fixed] Added tests on P0181's occupied-slot instance parO. They are nSB_parO (nSB = 1, nE = 0), slotPart_parO (positive control: the slot part at round 0 is ℓ₀(0) − ℓ₀(1)) and condLoss_sub_parO (condLoss_sub at round 0 against arm 1; the whole excess loss is the slot term). There is also an example sequence where the slot part is exactly 1 ≠ 0. PR.md's Tests section lists them.
Reviewer A (round 1): resolved — Tests.lean now has slotPart_parO (slot part at round 0 of P0181's occupied-slot instance = ℓ₀(0) − ℓ₀(1)), condLoss_sub_parO (the rearranged identity on parO) and an example where the slot term is exactly 1. This matches the control I checked in my own scratch.
Reviewer B (round 1): resolved — Tests.lean now has slotPart_parO (the slot part at round 0 of parO is ℓ₀(0) − ℓ₀(1), derived through occAt/bPol, not by unfolding to a constant), condLoss_sub_parO and an example where the slot term equals 1. I read them in the current revision.
Reviewer C (round 1): resolved — I read the current Tests.lean. slotPart_parO derives the slot part at round 0 of parO as ℓ₀(0) − ℓ₀(1) through occAt and bPol. condLoss_sub_parO instantiates the identity there, and an example makes the slot term exactly 1. The slot term is now exercised nonzero.

### Issue A2 (reviewer A, severity minor)
Location: Tests.lean (regret_base_arm1, nSB_base, nE_exp)
Problem: Carried from step 1. The tests use only instances without slot positions, so slotPart ≡ 0 and one weight is 0 in every test. The slot (probing) term, which the description lists as one of the three terms the rest of C9 bounds, is never exercised on an instance where it is non-zero. A positive control on P0181's parO (slotPart at round 0 = ℓ₀(0) − ℓ₀(1), verified in my scratch) would cover it. This is coverage only; the statements are correct.
Author (round 1): [fixed] Same fix as A1: slotPart_parO and condLoss_sub_parO exercise the slot term on parO, where it is ℓ₀(0) − ℓ₀(1), and an example makes it nonzero (= 1).
Reviewer A (round 1): resolved — Same fix as A1: the slot term is now exercised non-trivially on parO.
Reviewer B (round 1): resolved — Same fix as A1: the slot term is exercised nonzero on parO.
Reviewer C (round 1): resolved — Duplicate of A1, fixed by the same tests.

### Issue B1 (reviewer B, severity minor)
Location: Pool/P0188/Tests.lean
Problem: Test coverage only: every instance has S = 1 with a single position type, so slotPart is identically 0 and only one of the weights nE/S, nSB/S is nonzero. No test exercises the slot term (e.g. P0181's parO instance, where copy 0 occupies a slot) or a parameter set with both exploitation and slot/BASE positions. A positive control where (1/S)Σ_y slotPart is nonzero would show the decomposition is usable as advertised. Not a defect of the statements.
Author (round 1): [fixed] Added a positive control where (1/S)Σ_y slotPart is nonzero: slotPart_parO on P0181's parO gives ℓ₀(0) − ℓ₀(1), with an explicit sequence giving 1. condLoss_sub_parO instantiates the rearranged identity there. No instance mixes all three weights, because P0181's test instances have S = 1. The tests now cover each of the three terms nonzero, each in its own instance: aPol weight in nE_exp, bPol in regret_base_arm1, slot in parO.
Reviewer A (round 1): resolved — Each of the three terms is now exercised nonzero in some instance: the ALG weight in nE_exp, BASE in regret_base_arm1, the slot term in slotPart_parO/condLoss_sub_parO. No single instance mixes all three, because P0181's test instances have S = 1. That is a limit of the available instances, and the identity itself is kernel-checked.
Reviewer B (round 1): resolved — Each of the three terms is now exercised nonzero in some instance: ALG's weight in nE_exp, BASE's in regret_base_arm1, the slot term in slotPart_parO/condLoss_sub_parO. No instance mixes all three, but P0181's test instances have S = 1, and the identity itself is kernel-checked for general S. This is adequate coverage.
Reviewer C (round 1): resolved — Each of the three terms is now nonzero in some test: the ALG weight in nE_exp, BASE in regret_base_arm1, the slot term on parO. No test mixes all three, but P0181's instances have S = 1 and the identity is kernel-checked for general S.

### Issue B2 (reviewer B, severity minor)
Location: Pool/P0188/Tests.lean
Problem: (From step 1, test coverage only.) All instances have S = 1 with a single position type, so slotPart is identically 0 and only one weight is nonzero; no positive control exercises the slot term or a mixture of the three weights (e.g. P0181's parO instance with an occupied slot). Not a defect of the statements.
Author (round 1): [fixed] Same as B1: the slot term is now exercised on parO (slotPart_parO, condLoss_sub_parO, and a nonzero example).
Reviewer A (round 1): resolved — Same as B1.
Reviewer B (round 1): resolved — Duplicate of B1, resolved by the same tests.
Reviewer C (round 1): resolved — Duplicate of B1, same fix.

### Issue C1 (reviewer C, severity minor)
Location: PR.md title ('summed over rounds and coins … under the product coin law') and Limitations
Problem: The expectation Ex averages only the ROUND coins (position, draw, BASE coins). P0181's sampling coins ωs and filter coins φ are fixed parameters of every statement (regret_split, Ex_loss_eq, condLoss_sub) and are not averaged. The description never says this, and 'summed over … coins' could be read as covering all of the process's coins. The identity is conditional on ωs and φ. Averaging over their law (P0091/P0164/P0170) is immediate by linearity but is not done here. Please add one limitation line.
Author (round 1): [concede] Correct: Ex averages only the round coins, and ωs and φ are fixed parameters. PR.md now has the limitation line 'Only the ROUND coins are averaged …' and says that averaging over the sampling/filter coin law follows by linearity but is not done here. The title now reads 'summed over rounds and round coins (sampling/filter coins fixed)'. The Lean is unchanged; the statements were always conditional on ωs and φ.
Reviewer A (round 1): resolved — Correct observation: ωs and φ are fixed parameters in every statement, so Ex averages only the round coins. The revised title states it ('round coins (sampling/filter coins fixed)'), and the author added the limitation line. The Lean was always conditional on ωs and φ, so the fix is in the description only, as it should be.
Reviewer B (round 1): resolved — Correct observation: ωs and φ are fixed parameters of every statement, so Ex averages only the round coins. The author conceded and narrowed the title to 'round coins (sampling/filter coins fixed)', with a limitation line. The gate report shows the revised title. The Lean was always conditional on ωs and φ, so a description fix suffices.
Reviewer C (round 1): resolved — The gate report shows the revised title 'summed over rounds and round coins (sampling/filter coins fixed)'. That states exactly what the Lean proves: ωs and φ are fixed parameters of every statement. The author reports a matching limitation line; PR.md is not in my workspace, so I judge from the title and the author's account.


## Panel 1 (first): final votes
- Reviewer A: accept — regret_split is a correct, non-vacuous summation of P0181's per-round C1 identity under the i.i.d. product law of the round coins, with weights that sum to one and a slot term that carries no comparator. All raised issues were minor. Test coverage was fixed with positive controls on parO, and the scope (round coins only, sampling/filter coins fixed) is now stated in the title. No defect remains.
- Reviewer B: accept — regret_split is exactly P0166's C1 identity summed over rounds and averaged over the product law of P0181's round coins, for every comparator arm, with the sampling/filter coins fixed. The title and limitations now state this. All issues were test-coverage or wording points and are fixed in the current revision. No evidence of a defect was raised.
- Reviewer C: accept — P0188 proves a correct, meaningful identity: P0181's per-round C1 summed over rounds under the product law of the round coins, splitting the regret against any fixed arm into ALG, slot and BASE terms with weights nE/S, 1/S and nSB/S. The revision adds tests where the slot term is nonzero, and the title now says the sampling and filter coins are fixed. No defect remains.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands