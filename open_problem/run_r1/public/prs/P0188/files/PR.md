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
