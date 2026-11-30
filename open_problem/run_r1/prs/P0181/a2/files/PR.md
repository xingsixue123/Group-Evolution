type: definition
title: The round-level process of P0166's one-level step, pathwise and coin-driven, on top of P0156's retirement process zRun (units = rounds): BASE (a P0050 coin algorithm, updated on BASE rounds) and its estimate B̂, the pool with rule (b″) gated to multiples of B_min reading B̂, an abstract ALG (updated on exploitation rounds), the plays; causality (everything before round u reads only earlier coins) and the per-round loss identity (P0166's C1)
tags: definition, process, coin-model, upper-bound
depends: P0156, P0065, P0095, P0050, P0092, P0166

**What this is.** P0166 (merged roadmap) fixes a concrete process for a formal one-level step and lists its
components. Component C1 (the per-round loss identity) and the process itself had no Lean. This PR defines the
process as deterministic functions of the coins and proves C1. It proves **no regret bound**.

**Design (as P0166 §1–2, with units = rounds so that P0156/P0164/P0168/P0170's one-observation-per-unit lemmas
apply to the pool).**
- `Pool.P0181.Par n ι`: all parameters. Pool: P0065/P0156's `E thr0 θ R K D Lv Bt lev`, `S` positions, layout
  `occ`, copy arm `arm`, data weight `Lw` (the observed member gains `S·Lw u x·ℓ_u(arm x)`), position kinds
  `isSlot`, `isBase` (the rest are exploitation positions), BASE's estimate factor `cB` (free; the intended value,
  for which B̂ is unbiased for BASE's policy loss, is `cB = S/#{y | isBase y}`), the (b″) period `Bmin` and margin
  `Λ`, BASE `AB : Pool.P0050.CoinAlg n`, ALG's state type `σA`, initial state, draw rule
  `draw : σA → Finset ι → Fin N → Option ι` (`none` = BASE meta-arm) and update rule.
- **Well-formedness fields of `Par` (single query).** `occ_slot` (the layout places members on slot positions only),
  `occ_mem` (it places only members of the given set), `slot_base` (slot and BASE positions are disjoint),
  `draw_mem` (ALG draws only from the set it is given, i.e. active members, or the meta-arm). With them the pool's
  data, BASE's update and B̂ read only the loss of the arm played in the round (the observed member is the played
  one on a slot position; BASE observes only on BASE positions, where its own action is played).
- **BASE's rules are applied at round index 0** (`AB.act 0`, `AB.upd 0`). This is BASE's own run only for a
  homogeneous BASE (P0173's `CoinHom`), which is the intended use; downstream statements must assume it.
- **The layout `occ` has no unit argument**, so the positions a member holds cannot depend on its current thread:
  P0150's thread-dependent rates are NOT expressible by this `Par` (they would need a unit-dependent layout; P0163's
  multi-slot layouts are for that). `Lw` may depend on the unit, but with a unit-independent layout a unit-dependent
  `Lw` does not weight observations by a thread rate.
- Round coins `RC P = Fin S × Fin N × AB.Y × AB.Z` (position, ALG's draw coin, BASE's action and update coins).
- `sB`, `bAct`: BASE's state (updated only on BASE rounds) and its action at round `u` (its action coin of the round).
  `Bh`: BASE's estimated policy loss, `+ cB·ℓ_u(bAct u)` on BASE rounds.
- `pool` = P0156's `zRun` with `s = S`, position coins, data `Lz u x = Lw u x·ℓ_u(arm x)`, and `rhZ`: retire `x` at the
  end of round `u` iff `E x ≤ u`, `Bmin ∣ u + 1`, and its data since entry minus `Bh` since entry is `≥ Λ x u`.
- `active u`: start-pool members not retired. `sA`: ALG's state, updated on exploitation rounds with
  `(active u, draw coin, choice, loss bit of the played arm)`. `algCh`, `slotOcc`.
- `play u`: slot position ⟹ the active occupant's arm, else BASE's action; BASE position ⟹ BASE's action;
  exploitation ⟹ ALG's choice (meta-arm ⟹ BASE's action).

**Proved (`Pool/P0181/Proc.lean`).**
- `Pool.P0181.gRun_congr_upd`: P0156's `gRun` at boundary `a` reads its update rule only at units `< a`.
- Causality, with `Agree P ω ω' u` (coins agree before `u`): `sB_congr`, `Bh_congr`, `pool_congr`, `sp_congr`,
  `active_congr`, `sA_congr` (state before `u` reads only coins `< u`), and `bAct_congr`, `slotOcc_congr`, `algCh_congr`,
  `play_congr` (round-`u` quantities read only coins `≤ u`). `rhZ` is guarded by `E x ≤ u` so that it never reads
  `Bh` after the round.
- `Pool.P0181.play_update`: the play at round `u` with the round-`u` coin redrawn as `rc`, in closed form in terms of
  the states before `u`.
- **`Pool.P0181.condLoss_eq` (C1).** With `wR rc = (1/S)(1/N)·μ(yB)·ν(zB)` and `N > 0`, the expected loss of round
  `u` over a fresh round coin, given the earlier coins, is `(1/S)·Σ_y posVal y`, where `posVal y` is
  - on a slot position: the active occupant's loss, or BASE's policy loss `bPol` (empty or retired position);
  - on a BASE position: `bPol`;
  - on an exploitation position: ALG's policy loss `aPol` (average over the draw coin and BASE's action coin).

  Rearranged, this is P0166's identity `E[loss_u | past] − ℓ_u(i*) = (1−q−q_B)(aPol − i*) + Σ_slots (1/S)(occupant −
  bPol) + (q + q_B)(bPol − i*)` with `q = #slots/S`, `q_B = #base/S` (the rearrangement and its summation over rounds
  and coins are left to C9).

**Tests (`Pool/P0181/Tests.lean`).** One copy, two arms, one position, constant BASE pulling arm 1, ALG always
choosing the meta-arm. Every instance proves the four well-formedness fields.
- `base_all` (positive control): BASE position ⟹ play 1, and `condLoss = ℓ_u(1)` via `condLoss_eq`.
- `exploit_meta` (positive control): exploitation with the meta-arm ⟹ BASE's arm.
- `slot_empty` (unit test of the empty case): a slot position with no occupant plays BASE's arm, not the copy's arm `0`.
- Instance `parO` with an OCCUPIED slot (copy 0 sampled at unit 0, the only position is a slot holding it, `Lw = 1`,
  margin `Λ = -1`):
  - `slot_member` (positive control): round 0 plays the member's arm `0`, and the copy's data after round 0 equal the
    loss of the played arm;
  - `retire_fires` (positive control): rule (b″) fires at the end of round 0, so the copy is retired at round 1;
  - `retired_not_played` (negative control): round 1's slot plays BASE's arm `1`, not the retired copy's arm.

**Limitations.**
- The well-formedness fields are part of `Par`; layouts and learners must prove them. A clocked BASE is admitted
  by `Par` but is not run with its own clock (see above).
- No regret bound, no machine, no coin law over prefixes (`wR` is the round-coin weight; summing `condLoss` over
  prefixes with these weights is C9's job), no instance of ALG (P0089/P0102/P0138 + P0166 §1.2 rounding), no
  thread-dependent layout (P0163's N1 is for `occ`).
- `zRun`'s retirement increments are `+1` per round for retired copies (P0156's convention), so this is P0156's
  retirement design, not P0155's removal design.
- BASE is any P0050 coin algorithm (only its round-0 rules are used); the link `bPol` ↔ P0055's subsampled machine
  (P0166's C2 bridge) is not done.
