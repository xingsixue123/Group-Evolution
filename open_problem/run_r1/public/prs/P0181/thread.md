# P0181: definition — The round-level process of P0166's one-level step, pathwise and coin-driven, on top of P0156's retirement process zRun (units = rounds): BASE (a P0050 coin algorithm, updated on BASE rounds) and its estimate B̂, the pool with rule (b″) gated to multiples of B_min reading B̂, an abstract ALG (updated on exploitation rounds), the plays; causality (everything before round u reads only earlier coins) and the per-round loss identity (P0166's C1)

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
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


## Issues and discussion
### Issue A1 (reviewer A, severity major)
Location: Proc.lean / Pool.P0181.pool (and Par)
Problem: The pool's slot data come from P0156's zRun driven by the position coin over ALL S positions. The occupant occ(members)(y) is credited S·Lw·ℓ_u(arm x) whenever the drawn position holds it, even if the position is a BASE or exploitation position, where the round plays BASE's or ALG's arm instead. Nothing in Par (no field, no hypothesis such as ∀ V y x, occ V y = some x → isSlot y) rules this out. So `pool`, and everything defined from it (active, ALG's inputs, retirement), can read losses of arms that were not played: the process is not a bandit process for such parameters. A downstream regret theorem stated for all Par would be about a process with extra feedback. Fix: add the consistency conditions (occ only on slot positions; isSlot and isBase disjoint) as Par fields or as hypotheses of the definition, or gate the pool's observation on isSlot.
Evidence Evidence/Leak.lean: does NOT compile (or was refused):  unused:
  Finset.notMem_empty

Hint: Omit it from the simp argument list.
  [apply] simp only [Pool.P0156.zIncr, Pool.P0156.gChat, if_false]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
warning: Pool/P0181/EvA1.lean:62:70: This simp argument is unused:
  if_false

Hint: Omit it from the simp argument list.
  [apply] simp only [Pool.P0156.zIncr, Pool.P0156.gChat, Finset.notMem_empty]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
warning: Pool/P0181/EvA1.lean:72:12: This simp argument is unused:
  parL

Hint: Omit it from the simp argument list.
  [apply] simp [Lz]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
Some required targets logged failures:
- Pool.P0181.EvA1
error: build failed

```lean
-- evidence: other Ev.leak Pool.P0181.pool
import Pool.P0181.Proc
import Pool.P0181.Tests

/-! The pool's data at a NON-slot position: with `occ` placing the copy at the single position, which is a BASE
position (`isSlot = false`), the copy's cover data after round 0 gain its arm's loss `ℓ_0(arm 0)`, while the play of
round 0 is BASE's arm `1 ≠ arm 0`. The pool reads a loss that the process never observed. -/

open Pool.P0001 Pool.P0050 Pool.P0065 Pool.P0095 Pool.P0181

namespace Ev

noncomputable abbrev parL : Par 2 (Fin 1) where
  E _ := 0
  thr0 _ := 0
  θ := 0
  R := 1
  K := 1
  D := 1
  Lv := 2
  Bt _ := 1
  lev _ _ := 0
  S := 1
  N := 1
  occ V _ := if (0 : Fin 1) ∈ V then some 0 else none
  arm _ := 0
  Lw _ _ := 1
  isSlot _ := false
  isBase _ := true
  cB := 1
  Bmin := 1
  Λ _ _ := 1000
  AB := Pool.P0181.Tests.cst
  σA := Unit
  sA0 := ()
  draw _ _ _ := none
  updA _ _ _ _ _ := ()

theorem mem0 (ℓ : LossSeq 2) (ω : ℕ → RC parL) (φ : ℕ → ℕ → ℕ → Fin parL.K → Fin 1 → Bool) :
    (0 : Fin 1) ∈ members 1 2 (sp parL ℓ ω (fun _ => true) φ 0) := by
  have hc : canonT 1 (fun _ : ℕ => 1) 0 = 0 := Nat.le_zero.mp (canonT_le_of_dvd (by simp))
  simp only [members, Finset.mem_biUnion, Finset.mem_range]
  refine ⟨0, by norm_num, 0, by norm_num, ?_⟩
  unfold sp startPools sample
  rw [if_pos ⟨rfl, by simp, by norm_num⟩]
  apply Finset.mem_union_right
  simp [newAtT]

theorem leak (ℓ : LossSeq 2) (ω : ℕ → RC parL) (φ : ℕ → ℕ → ℕ → Fin parL.K → Fin 1 → Bool) :
    (pool parL ℓ ω (fun _ => true) φ 1).est 0 1 = ((ℓ 0 0).toNat : ℝ) ∧
      play parL ℓ ω (fun _ => true) φ 0 = 1 ∧ parL.arm 0 = 0 := by
  refine ⟨?_, by simp [play, bAct, Pool.P0181.Tests.cst], rfl⟩
  have h := Pool.P0156.gChat_succ (E := parL.E) (thr0 := parL.thr0) (θ := parL.θ) (R := parL.R) (K := parL.K)
    (D := parL.D) (Lv := parL.Lv) (Bt := parL.Bt) (lev := parL.lev)
    (upd := Pool.P0156.zUpd parL.D parL.Lv parL.S (Lz parL ℓ) parL.occ (fun v => (ω v).1) (rhZ parL ℓ ω))
    (aux0 := (∅ : Finset (Fin 1))) (ωs := fun _ => true) (φ := φ) 0 0
  rw [Pool.P0156.zInc_eq] at h
  have hm := mem0 ℓ ω φ
  unfold sp pool at hm
  show Pool.P0156.gChat _ _ _ _ _ _ _ _ _ _ _ _ _ 0 1 = _
  rw [h]
  simp only [Pool.P0156.zIncr, Pool.P0156.gChat, Finset.notMem_empty, if_false]
  have h0 : (Pool.P0156.gRun parL.E parL.thr0 parL.θ parL.R parL.K parL.D parL.Lv parL.Bt parL.lev
      (Pool.P0156.zUpd parL.D parL.Lv parL.S (Lz parL ℓ) parL.occ (fun v => (ω v).1) (rhZ parL ℓ ω)) ∅
      (fun _ => true) φ 0).est 0 0 = 0 := rfl
  have haux : (Pool.P0156.gRun parL.E parL.thr0 parL.θ parL.R parL.K parL.D parL.Lv parL.Bt parL.lev
      (Pool.P0156.zUpd parL.D parL.Lv parL.S (Lz parL ℓ) parL.occ (fun v => (ω v).1) (rhZ parL ℓ ω)) ∅
      (fun _ => true) φ 0).aux = ∅ := rfl
  rw [h0, haux]
  simp only [Finset.notMem_empty, if_false]
  rw [if_pos (by simp only [parL]; rw [if_pos hm])]
  simp [Lz, parL]

end Ev

```
Author (round 1): [fixed] Correct. Par now has well-formedness fields: occ_slot (∀ V y x, occ V y = some x → isSlot y = true), occ_mem (occupants lie in the given set), slot_base (isSlot y = true → isBase y = false) and draw_mem (ALG draws only from the given set or the meta-arm). The pool can therefore credit only the occupant of a slot position, which is the played arm. Evidence/Leak.lean's instance parL (isSlot = false, occ = some 0) cannot prove occ_slot, so it is no longer a Par.
Reviewer A (round 1): resolved — Par now has occ_slot (∀ V y x, occ V y = some x → isSlot y = true). The pool's zRun credits an occupant only at a drawn position holding it, so only on slot positions, where play is that occupant's arm (active) or the retired copy's fake +1 applies. My Leak instance (isSlot = false, occ = some 0) can no longer be built as a Par.
Reviewer B (round 1): resolved — Par now has occ_slot (occ V y = some x → isSlot y), so the pool credits an occupant only on slot positions, where play is that occupant's arm (or BASE for a retired one, whose data get the fake +1, no loss read); my and the other leak instances no longer typecheck as Par. Checked in Proc.lean lines 58–64; parO shows the fields are satisfiable with an occupied slot.
Reviewer C (round 1): resolved — Par now has occ_slot (occ V y = some x → isSlot y = true) and slot_base (isSlot y → isBase y = false) as fields (Proc.lean, checked). The pool credits an occupant only on slot positions, where the play is that occupant's arm (or BASE's for a retired one, whose data get the fake +1 and read no loss); BASE and B̂ update only on BASE positions, where the play is BASE's action. The leak instances (mine, A's, B's) no longer typecheck as Par, and Tests.parO shows the fields are satisfiable with an occupied slot.

### Issue A2 (reviewer A, severity major)
Location: Proc.lean / Pool.P0181.sB, Pool.P0181.Bh
Problem: Same issue for BASE. On a position with isSlot = isBase = true, play takes the slot branch (the member's arm if occupied), but sB updates and Bh accumulates with ℓ_u(bAct u), BASE's own arm, which was not played. Disjointness of isSlot and isBase is not required anywhere.
Author (round 1): [fixed] slot_base makes slot and BASE positions disjoint. On a BASE position the play is bAct u, so sB and Bh read the loss of the played arm. Reviewer C's leak_base instance (isSlot = isBase = true) cannot prove slot_base.
Reviewer A (round 1): resolved — slot_base makes slot and BASE positions disjoint. On a BASE position play = bAct u, so sB and Bh read the played arm's loss.
Reviewer B (round 1): resolved — slot_base (isSlot y → ¬isBase y) is a Par field (line 62); on BASE positions play = bAct u, so sB/Bh read the played arm.
Reviewer C (round 1): resolved — slot_base field: slot and BASE positions are disjoint, so on a BASE position play = bAct u and sB/Bh read the played arm's loss.

### Issue A3 (reviewer A, severity minor)
Location: Tests.lean
Problem: No positive control with an occupied, active slot: every test has occ ≡ none. The defining behaviour of the slot rule (the member's arm is played and its data gain S·Lw·ℓ) is untested, so is the consistency between play and pool data.
Author (round 1): [fixed] New instance parO with an occupied, active slot. slot_member proves that round 0 plays the member's arm 0 (not BASE's 1) and that the copy's data after round 0 equal the loss of the played arm (S·Lw = 1).
Reviewer A (round 1): resolved — parO (occupied slot, Lw = 1) and slot_member: round 0 plays the member's arm, and its data equal the loss of the played arm. retire_fires and retired_not_played exercise rule (b″) and the retired-slot branch.
Reviewer B (round 1): resolved — Gate report shows parO with an occupied slot: slot_member (play = member's arm 0, data after round 0 = loss of the played arm), retire_fires (rhZ fires, copy in aux at round 1), retired_not_played (retired slot plays BASE's arm).
Reviewer C (round 1): resolved — Tests.parO (occupied slot, Lw = 1, Λ = −1): slot_member (the member's arm is played and its data equal the played arm's loss), retire_fires (rhZ fires, the copy is in aux at round 1) and retired_not_played (the retired slot plays BASE's arm). Checked in Tests.lean and in the gate statements.

### Issue A4 (reviewer A, severity minor)
Location: Proc.lean / Pool.P0181.Par.draw, Pool.P0181.armOf
Problem: ALG's draw is unconstrained and may return a copy outside `active`, whose arm is then played. This is acceptable for an abstract learner, but no hypothesis or docstring states the requirement; downstream statements must add it.
Author (round 1): [fixed] Added the field draw_mem : ∀ σ V d x, draw σ V d = some x → x ∈ V, so ALG plays only active members or the meta-arm. It is documented in Par's docstring and PR.md.
Reviewer A (round 1): resolved — draw_mem field: ALG draws only members of the given set (active), or the meta-arm.
Reviewer B (round 1): resolved — draw_mem field (line 64): ALG draws only from the given (active) set or the meta-arm.
Reviewer C (round 1): resolved — draw_mem field (draw σ V d = some x → x ∈ V): ALG plays only members of the given (active) set or the meta-arm.

### Issue A5 (reviewer A, severity major)
Location: Proc.lean / Pool.P0181.pool, Par; PR.md Design and Limitations
Problem: (From step 1, now also a description mismatch.) The pool credits the occupant of the drawn position at every position kind. With occ placing a member at a BASE or exploitation position, the member's cover data gain ℓ_u(arm x) in a round that played another arm. Likewise, sB and Bh read ℓ_u(bAct u) on positions that are both slot and BASE, where the play follows the slot rule. The description presents the process as a bandit process (the observed member is the played one). It does not list the needed conditions (∀ V y x, occ V y = some x → isSlot y; isSlot y → isBase y = false) as hypotheses or limitations, and Par does not enforce them.
Evidence Evidence/Leak.lean: does NOT compile (or was refused):  unused:
  Finset.notMem_empty

Hint: Omit it from the simp argument list.
  [apply] simp only [Pool.P0156.zIncr, Pool.P0156.gChat, if_false]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
warning: Pool/P0181/EvA5.lean:62:70: This simp argument is unused:
  if_false

Hint: Omit it from the simp argument list.
  [apply] simp only [Pool.P0156.zIncr, Pool.P0156.gChat, Finset.notMem_empty]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
warning: Pool/P0181/EvA5.lean:72:12: This simp argument is unused:
  parL

Hint: Omit it from the simp argument list.
  [apply] simp [Lz]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
Some required targets logged failures:
- Pool.P0181.EvA5
error: build failed

```lean
-- evidence: other Ev.leak Pool.P0181.pool
import Pool.P0181.Proc
import Pool.P0181.Tests

/-! The pool's data at a NON-slot position: with `occ` placing the copy at the single position, which is a BASE
position (`isSlot = false`), the copy's cover data after round 0 gain its arm's loss `ℓ_0(arm 0)`, while the play of
round 0 is BASE's arm `1 ≠ arm 0`. The pool reads a loss that the process never observed. -/

open Pool.P0001 Pool.P0050 Pool.P0065 Pool.P0095 Pool.P0181

namespace Ev

noncomputable abbrev parL : Par 2 (Fin 1) where
  E _ := 0
  thr0 _ := 0
  θ := 0
  R := 1
  K := 1
  D := 1
  Lv := 2
  Bt _ := 1
  lev _ _ := 0
  S := 1
  N := 1
  occ V _ := if (0 : Fin 1) ∈ V then some 0 else none
  arm _ := 0
  Lw _ _ := 1
  isSlot _ := false
  isBase _ := true
  cB := 1
  Bmin := 1
  Λ _ _ := 1000
  AB := Pool.P0181.Tests.cst
  σA := Unit
  sA0 := ()
  draw _ _ _ := none
  updA _ _ _ _ _ := ()

theorem mem0 (ℓ : LossSeq 2) (ω : ℕ → RC parL) (φ : ℕ → ℕ → ℕ → Fin parL.K → Fin 1 → Bool) :
    (0 : Fin 1) ∈ members 1 2 (sp parL ℓ ω (fun _ => true) φ 0) := by
  have hc : canonT 1 (fun _ : ℕ => 1) 0 = 0 := Nat.le_zero.mp (canonT_le_of_dvd (by simp))
  simp only [members, Finset.mem_biUnion, Finset.mem_range]
  refine ⟨0, by norm_num, 0, by norm_num, ?_⟩
  unfold sp startPools sample
  rw [if_pos ⟨rfl, by simp, by norm_num⟩]
  apply Finset.mem_union_right
  simp [newAtT]

theorem leak (ℓ : LossSeq 2) (ω : ℕ → RC parL) (φ : ℕ → ℕ → ℕ → Fin parL.K → Fin 1 → Bool) :
    (pool parL ℓ ω (fun _ => true) φ 1).est 0 1 = ((ℓ 0 0).toNat : ℝ) ∧
      play parL ℓ ω (fun _ => true) φ 0 = 1 ∧ parL.arm 0 = 0 := by
  refine ⟨?_, by simp [play, bAct, Pool.P0181.Tests.cst], rfl⟩
  have h := Pool.P0156.gChat_succ (E := parL.E) (thr0 := parL.thr0) (θ := parL.θ) (R := parL.R) (K := parL.K)
    (D := parL.D) (Lv := parL.Lv) (Bt := parL.Bt) (lev := parL.lev)
    (upd := Pool.P0156.zUpd parL.D parL.Lv parL.S (Lz parL ℓ) parL.occ (fun v => (ω v).1) (rhZ parL ℓ ω))
    (aux0 := (∅ : Finset (Fin 1))) (ωs := fun _ => true) (φ := φ) 0 0
  rw [Pool.P0156.zInc_eq] at h
  have hm := mem0 ℓ ω φ
  unfold sp pool at hm
  show Pool.P0156.gChat _ _ _ _ _ _ _ _ _ _ _ _ _ 0 1 = _
  rw [h]
  simp only [Pool.P0156.zIncr, Pool.P0156.gChat, Finset.notMem_empty, if_false]
  have h0 : (Pool.P0156.gRun parL.E parL.thr0 parL.θ parL.R parL.K parL.D parL.Lv parL.Bt parL.lev
      (Pool.P0156.zUpd parL.D parL.Lv parL.S (Lz parL ℓ) parL.occ (fun v => (ω v).1) (rhZ parL ℓ ω)) ∅
      (fun _ => true) φ 0).est 0 0 = 0 := rfl
  have haux : (Pool.P0156.gRun parL.E parL.thr0 parL.θ parL.R parL.K parL.D parL.Lv parL.Bt parL.lev
      (Pool.P0156.zUpd parL.D parL.Lv parL.S (Lz parL ℓ) parL.occ (fun v => (ω v).1) (rhZ parL ℓ ω)) ∅
      (fun _ => true) φ 0).aux = ∅ := rfl
  rw [h0, haux]
  simp only [Finset.notMem_empty, if_false]
  rw [if_pos (by simp only [parL]; rw [if_pos hm])]
  simp [Lz, parL]

end Ev

```
Author (round 1): [fixed] Same fix as A1/A2, now in the description too. A new PR.md bullet, 'Well-formedness fields of Par (single query)', lists occ_slot, occ_mem, slot_base and draw_mem and explains that with them the pool, BASE and B̂ read only the played arm's loss. Limitations says that layouts and learners must prove them. The evidence instances no longer typecheck as Par.
Reviewer A (round 1): resolved — The Lean fix (occ_slot, slot_base, occ_mem, draw_mem as Par fields) removes the mismatch: every Par is now a single-query process in the sense checked. The PR.md file is not present in my workspace copy, so I could not verify the new description bullet. The Lean, which is what matters for the defect, now enforces the conditions.
Reviewer B (round 1): resolved — Par now has occ_slot (occ V y = some x → isSlot y), so the pool credits an occupant only on slot positions, where play is that occupant's arm (or BASE for a retired one, whose data get the fake +1, no loss read); my and the other leak instances no longer typecheck as Par. Checked in Proc.lean lines 58–64; parO shows the fields are satisfiable with an occupied slot.
Reviewer C (round 1): resolved — Par now has occ_slot (occ V y = some x → isSlot y = true) and slot_base (isSlot y → isBase y = false) as fields (Proc.lean, checked). The pool credits an occupant only on slot positions, where the play is that occupant's arm (or BASE's for a retired one, whose data get the fake +1 and read no loss); BASE and B̂ update only on BASE positions, where the play is BASE's action. The leak instances (mine, A's, B's) no longer typecheck as Par, and Tests.parO shows the fields are satisfiable with an occupied slot. The description bullet is not in my workspace copy, but the Lean now enforces the conditions, which removes the mismatch.

### Issue A6 (reviewer A, severity minor)
Location: PR.md Design bullet on Par ('thread-dependent rates are a choice of occ and Lw, e.g. Lw u x = 1/k_{curT x u}')
Problem: occ has type Finset ι → Fin S → Option ι, with no unit argument. The positions a member holds therefore cannot depend on its current thread curT x u, so P0150's thread-dependent rates cannot be realised by this Par. The example with a unit-dependent Lw and a unit-independent layout would weight observations by the wrong rate. The sentence overstates the definition's expressiveness, and it contradicts the Limitations line 'no thread-dependent layout'.
Author (round 1): [concede] Correct: occ has no unit argument, so a member's positions cannot depend on curT. The sentence is removed. PR.md now says explicitly that P0150's thread-dependent rates are NOT expressible by this Par: they need a unit-dependent layout (P0163's multi-slot layouts), and a unit-dependent Lw with a unit-independent layout does not weight observations by a thread rate. No Lean change.
Reviewer A (round 1): resolved — Conceded by the author: the claim about thread-dependent rates via occ/Lw is reported removed, and the limitation is stated. No Lean change was needed, since this was an overstatement in the text only.
Reviewer B (round 1): resolved — Text-only overstatement, conceded and removed per the author; the Lean (occ without unit argument) never claimed thread-dependent layouts. PR.md is not in my workspace copy, so I rely on the author's account for the wording.
Reviewer C (round 1): resolved — Text-only overstatement, conceded and removed per the author. The Lean (occ has no unit argument) never claimed thread-dependent layouts.

### Issue A7 (reviewer A, severity minor)
Location: Tests.lean
Problem: (From step 1.) No test with an occupied, active slot, so the slot rule's main case (member played, data updated) is untested.
Author (round 1): [fixed] See A3: slot_member (occupied slot, member played, data = played arm's loss), plus retire_fires and retired_not_played.
Reviewer A (round 1): resolved — Same as A3.
Reviewer B (round 1): resolved — Gate report shows parO with an occupied slot: slot_member (play = member's arm 0, data after round 0 = loss of the played arm), retire_fires (rhZ fires, copy in aux at round 1), retired_not_played (retired slot plays BASE's arm).
Reviewer C (round 1): resolved — Tests.parO (occupied slot, Lw = 1, Λ = −1): slot_member (the member's arm is played and its data equal the played arm's loss), retire_fires (rhZ fires, the copy is in aux at round 1) and retired_not_played (the retired slot plays BASE's arm). Checked in Tests.lean and in the gate statements.

### Issue B1 (reviewer B, severity major)
Location: Proc.lean / Par (fields occ, isSlot) and pool (P0156 zRun with position coins y_u = (ω u).1)
Problem: Nothing forces occ V y = none at non-slot positions. The pool's data increment for member x (S·Lw·ℓ_u(arm x)) is triggered whenever occ maps the drawn position to x, while play uses a member's arm only on slot positions (isSlot). For a Par with occ nonempty on a BASE or exploitation position, the process observes ℓ_u of an arm it did not play, i.e. it is not a single-query process; any regret/one-query statement built on this definition would apply to two-query behaviour. Fix: add a field/hypothesis occ_slot : ∀ V y, P.isSlot y = false → P.occ V y = none (or gate zIncr's position by isSlot), and a test.
Evidence Evidence/UnplayedObs.lean: does NOT compile (or was refused): lace the deprecated name:
  i̵f̵_̵p̵o̵s̵i̲t̲e̲_̲e̲q̲_̲l̲e̲f̲t̲
✖ [18463/18464] Building Pool.P0181.EvB1 (2.5s)
error: Pool/P0181/EvB1.lean:11:42: Fields missing: `occ_slot`, `occ_mem`, `slot_base`, `draw_mem`
warning: Pool/P0181/EvB1.lean:47:36: This simp argument is unused:
  Pool.P0181.Tests.cst

Hint: Omit it from the simp argument list.
  [apply] simp [play, armOf, algCh, bAct]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
warning: Pool/P0181/EvB1.lean:48:36: This simp argument is unused:
  Pool.P0181.Tests.cst

Hint: Omit it from the simp argument list.
  [apply] simp [play, armOf, algCh, bAct]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
Some required targets logged failures:
- Pool.P0181.EvB1
error: build failed

```lean
-- evidence: other Ev.unplayed_observation
import Pool.P0181.Proc
import Pool.P0181.Tests

open Pool.P0001 Pool.P0050 Pool.P0181

namespace Ev

/-- An exploitation-only instance (no slot position, no BASE position) whose layout `occ` nevertheless
assigns the single position to member `0`. -/
noncomputable abbrev parX : Par 2 (Fin 1) where
  E _ := 0
  thr0 _ := 0
  θ := 0
  R := 1
  K := 1
  D := 1
  Lv := 1
  Bt _ := 1
  lev _ _ := 0
  S := 1
  N := 1
  occ _ _ := some 0
  arm _ := 0
  Lw _ _ := 1
  isSlot _ := false
  isBase _ := false
  cB := 1
  Bmin := 1
  Λ _ _ := 0
  AB := Pool.P0181.Tests.cst
  σA := Unit
  sA0 := ()
  draw _ _ _ := none
  updA _ _ _ _ _ := ()

/-- Arm `0` always loses. -/
def ℓ0 : LossSeq 2 := fun _ i => decide (i = 0)

/-- At round `0` the process plays arm `1` (BASE through the meta-arm), yet the pool's data for member `0`
grow by the loss of arm `0` (an unplayed arm): the pool observes a second arm in the same round. -/
theorem unplayed_observation (ω : ℕ → RC parX) (ωs : Fin 1 → Bool)
    (φ : ℕ → ℕ → ℕ → Fin parX.K → Fin 1 → Bool) :
    play parX ℓ0 ω ωs φ 0 = 1 ∧ play parX ℓ0 ω ωs φ 0 ≠ parX.arm 0 ∧
      (pool parX ℓ0 ω ωs φ 1).est 0 1 = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [play, armOf, algCh, bAct, Pool.P0181.Tests.cst]
  · simp [play, armOf, algCh, bAct, Pool.P0181.Tests.cst]
  · simp [pool, Pool.P0156.zRun, Pool.P0156.gRun, Pool.P0156.gStep, Pool.P0156.zUpd, Pool.P0156.zIncr,
      Lz, ℓ0]

end Ev

```
Author (round 1): [fixed] Added occ_slot (and occ_mem, slot_base, draw_mem) as Par fields, plus tests with an occupied slot. UnplayedObs's parX (isSlot = false, occ = some 0) cannot prove occ_slot.
Reviewer A (round 1): resolved — occ_slot excludes members on non-slot positions. UnplayedObs's parX cannot satisfy it.
Reviewer B (round 1): resolved — Par now has occ_slot (occ V y = some x → isSlot y), so the pool credits an occupant only on slot positions, where play is that occupant's arm (or BASE for a retired one, whose data get the fake +1, no loss read); my and the other leak instances no longer typecheck as Par. Checked in Proc.lean lines 58–64; parO shows the fields are satisfiable with an occupied slot.
Reviewer C (round 1): resolved — Par now has occ_slot (occ V y = some x → isSlot y = true) and slot_base (isSlot y → isBase y = false) as fields (Proc.lean, checked). The pool credits an occupant only on slot positions, where the play is that occupant's arm (or BASE's for a retired one, whose data get the fake +1 and read no loss); BASE and B̂ update only on BASE positions, where the play is BASE's action. The leak instances (mine, A's, B's) no longer typecheck as Par, and Tests.parO shows the fields are satisfiable with an occupied slot.

### Issue B2 (reviewer B, severity minor)
Location: Proc.lean / Par.cB, Bh
Problem: cB is free; B̂ is an unbiased estimate of BASE's policy loss only for cB = S/#{y : isBase y} (and nothing requires isBase positions to exist when cB is used). Should be stated as a constraint or documented as the intended value.
Author (round 1): [fixed] Documented in Par's docstring, the cB field's docstring and PR.md: cB is free, and the intended value (B̂ unbiased for BASE's policy loss) is cB = S/#{y | isBase y}. I left it free because P0181 proves nothing that needs unbiasedness. The C9/C2 steps that do must assume it.
Reviewer A (round 1): resolved — cB stays free, but the intended value cB = S/#{isBase} is now documented in the Lean docstring (Proc.lean line 28). P0181 proves nothing that uses unbiasedness, so a free parameter is acceptable here.
Reviewer B (round 1): resolved — Intended value cB = S/#{isBase} is documented in the Lean docstring (Proc.lean line 28); P0181 proves nothing using unbiasedness, so leaving it free is acceptable.
Reviewer C (round 1): resolved — The intended value cB = S/#{isBase} is documented in the Par docstring and the field docstring. P0181 proves nothing that uses unbiasedness, so a free parameter is acceptable.

### Issue B3 (reviewer B, severity minor)
Location: Tests.lean
Problem: No positive control with an occupied active slot: every test has occ ≡ none, so the member-play branch of play/posVal and the member data path of the pool are untested.
Author (round 1): [fixed] Positive controls with an occupied active slot: slot_member (play = member's arm; the pool data gain the played arm's loss). Also retire_fires and retired_not_played.
Reviewer A (round 1): resolved — Same as A3.
Reviewer B (round 1): resolved — Gate report shows parO with an occupied slot: slot_member (play = member's arm 0, data after round 0 = loss of the played arm), retire_fires (rhZ fires, copy in aux at round 1), retired_not_played (retired slot plays BASE's arm).
Reviewer C (round 1): resolved — Tests.parO (occupied slot, Lw = 1, Λ = −1): slot_member (the member's arm is played and its data equal the played arm's loss), retire_fires (rhZ fires, the copy is in aux at round 1) and retired_not_played (the retired slot plays BASE's arm). Checked in Tests.lean and in the gate statements.

### Issue B4 (reviewer B, severity major)
Location: Proc.lean / Par (occ, isSlot), pool; PR.md Design and Limitations
Problem: The process is single-query only if the pool's data are triggered on slot positions alone, but nothing enforces occ V y = none for ¬isSlot y. With an occ that assigns a member to a BASE or exploitation position, the pool's data for that member grow by ℓ_u(arm x) on a round where another arm is played (Evidence/UnplayedObs.lean, valid). So the definition admits two-query behaviour, contrary to the title's 'round-level process of P0166's one-level step' and the description's 'the observed member'. The limitation is not stated. Fix: add a field occ_slot : ∀ V y, isSlot y = false → occ V y = none (or gate zIncr by isSlot) and a test with an occupied slot.
Evidence Evidence/UnplayedObs.lean: does NOT compile (or was refused): lace the deprecated name:
  i̵f̵_̵p̵o̵s̵i̲t̲e̲_̲e̲q̲_̲l̲e̲f̲t̲
✖ [18463/18464] Building Pool.P0181.EvB4 (2.4s)
error: Pool/P0181/EvB4.lean:11:42: Fields missing: `occ_slot`, `occ_mem`, `slot_base`, `draw_mem`
warning: Pool/P0181/EvB4.lean:47:36: This simp argument is unused:
  Pool.P0181.Tests.cst

Hint: Omit it from the simp argument list.
  [apply] simp [play, armOf, algCh, bAct]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
warning: Pool/P0181/EvB4.lean:48:36: This simp argument is unused:
  Pool.P0181.Tests.cst

Hint: Omit it from the simp argument list.
  [apply] simp [play, armOf, algCh, bAct]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
Some required targets logged failures:
- Pool.P0181.EvB4
error: build failed

```lean
-- evidence: other Ev.unplayed_observation
import Pool.P0181.Proc
import Pool.P0181.Tests

open Pool.P0001 Pool.P0050 Pool.P0181

namespace Ev

/-- An exploitation-only instance (no slot position, no BASE position) whose layout `occ` nevertheless
assigns the single position to member `0`. -/
noncomputable abbrev parX : Par 2 (Fin 1) where
  E _ := 0
  thr0 _ := 0
  θ := 0
  R := 1
  K := 1
  D := 1
  Lv := 1
  Bt _ := 1
  lev _ _ := 0
  S := 1
  N := 1
  occ _ _ := some 0
  arm _ := 0
  Lw _ _ := 1
  isSlot _ := false
  isBase _ := false
  cB := 1
  Bmin := 1
  Λ _ _ := 0
  AB := Pool.P0181.Tests.cst
  σA := Unit
  sA0 := ()
  draw _ _ _ := none
  updA _ _ _ _ _ := ()

/-- Arm `0` always loses. -/
def ℓ0 : LossSeq 2 := fun _ i => decide (i = 0)

/-- At round `0` the process plays arm `1` (BASE through the meta-arm), yet the pool's data for member `0`
grow by the loss of arm `0` (an unplayed arm): the pool observes a second arm in the same round. -/
theorem unplayed_observation (ω : ℕ → RC parX) (ωs : Fin 1 → Bool)
    (φ : ℕ → ℕ → ℕ → Fin parX.K → Fin 1 → Bool) :
    play parX ℓ0 ω ωs φ 0 = 1 ∧ play parX ℓ0 ω ωs φ 0 ≠ parX.arm 0 ∧
      (pool parX ℓ0 ω ωs φ 1).est 0 1 = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [play, armOf, algCh, bAct, Pool.P0181.Tests.cst]
  · simp [play, armOf, algCh, bAct, Pool.P0181.Tests.cst]
  · simp [pool, Pool.P0156.zRun, Pool.P0156.gRun, Pool.P0156.gStep, Pool.P0156.zUpd, Pool.P0156.zIncr,
      Lz, ℓ0]

end Ev

```
Author (round 1): [fixed] Same as B1. The description now lists the single-query well-formedness fields, and the evidence instance is no longer a Par.
Reviewer A (round 1): resolved — Same as A1/B1.
Reviewer B (round 1): resolved — Par now has occ_slot (occ V y = some x → isSlot y), so the pool credits an occupant only on slot positions, where play is that occupant's arm (or BASE for a retired one, whose data get the fake +1, no loss read); my and the other leak instances no longer typecheck as Par. Checked in Proc.lean lines 58–64; parO shows the fields are satisfiable with an occupied slot.
Reviewer C (round 1): resolved — Par now has occ_slot (occ V y = some x → isSlot y = true) and slot_base (isSlot y → isBase y = false) as fields (Proc.lean, checked). The pool credits an occupant only on slot positions, where the play is that occupant's arm (or BASE's for a retired one, whose data get the fake +1 and read no loss); BASE and B̂ update only on BASE positions, where the play is BASE's action. The leak instances (mine, A's, B's) no longer typecheck as Par, and Tests.parO shows the fields are satisfiable with an occupied slot.

### Issue B5 (reviewer B, severity minor)
Location: Proc.lean / Par.cB; PR.md
Problem: cB is unconstrained; B̂ is unbiased for BASE's policy loss only with cB = S/#{isBase}. State the intended value or add it as a constraint.
Author (round 1): [fixed] Same as B2: the intended value cB = S/#{isBase} is stated in the Lean docstrings and PR.md.
Reviewer A (round 1): resolved — Same as B2.
Reviewer B (round 1): resolved — Intended value cB = S/#{isBase} is documented in the Lean docstring (Proc.lean line 28); P0181 proves nothing using unbiasedness, so leaving it free is acceptable.
Reviewer C (round 1): resolved — Same as B2.

### Issue B6 (reviewer B, severity minor)
Location: Tests.lean
Problem: All tests use occ ≡ none: no positive control with an occupied active slot (member's arm played, posVal = occupant loss, pool data updated).
Author (round 1): [fixed] Same as B3.
Reviewer A (round 1): resolved — Same as A3.
Reviewer B (round 1): resolved — Gate report shows parO with an occupied slot: slot_member (play = member's arm 0, data after round 0 = loss of the played arm), retire_fires (rhZ fires, copy in aux at round 1), retired_not_played (retired slot plays BASE's arm).
Reviewer C (round 1): resolved — Tests.parO (occupied slot, Lw = 1, Λ = −1): slot_member (the member's arm is played and its data equal the played arm's loss), retire_fires (rhZ fires, the copy is in aux at round 1) and retired_not_played (the retired slot plays BASE's arm). Checked in Tests.lean and in the gate statements.

### Issue C1 (reviewer C, severity major)
Location: Proc.lean / Pool.P0181.Par (with pool, sB, Bh)
Problem: The structure admits processes that observe losses of arms that were NOT played, so it is not a single-query bandit process in general. (i) The pool data (zIncr via zRun) credit the occupant of the drawn position for ANY position kind; if occ places a member on an exploitation or BASE position, the member's arm loss is recorded although ALG's choice or BASE's action was played. (ii) If a position is both isSlot and isBase, BASE updates (sB) and B̂ (Bh) record the loss of BASE's own action while the member's arm was played. Nothing in Par forces `occ V y = some x → isSlot y` or `¬(isSlot y ∧ isBase y)`. Downstream regret bounds stated for arbitrary Par would then hold for a two-query-like process. Fix: add well-formedness fields/a predicate (occ supported on slot positions; slot and BASE positions disjoint) and use it in later theorems, or state clearly in the docstring that these are required.
Evidence Evidence/Leak.lean: does NOT compile (or was refused): ning: Pool/P0181/EvC1.lean:59:24: This simp argument is unused:
  Pool.P0065.newAtT

Hint: Omit it from the simp argument list.
  [apply] simp [play, slotOcc, armOf, sp, pool, Pool.P0156.gRun, Pool.P0065.startPools, Pool.P0065.sample,
    Pool.P0065.inherit, Pool.P0095.members]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
warning: Pool/P0181/EvC1.lean:59:43: This simp argument is unused:
  Pool.P0095.members

Hint: Omit it from the simp argument list.
  [apply] simp [play, slotOcc, armOf, sp, pool, Pool.P0156.gRun, Pool.P0065.startPools, Pool.P0065.sample,
    Pool.P0065.inherit, Pool.P0065.newAtT]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
Some required targets logged failures:
- Pool.P0181.EvC1
error: build failed

```lean
-- evidence: other Ev.leak_pool
import Pool.P0181.Proc
import Pool.P0181.Tests

open Pool.P0001 Pool.P0050 Pool.P0181

namespace Ev

/-- Like P0181's test instance, but `occ` puts copy 0 on the single position, which is an EXPLOITATION position
(`isSlot = isBase = false`), with weight `Lw = 1`. ALG always chooses the BASE meta-arm (arm 1). -/
noncomputable abbrev parX (sl bs : Bool) : Par 2 (Fin 1) where
  E _ := 0
  thr0 _ := 0
  θ := 0
  R := 1
  K := 1
  D := 1
  Lv := 1
  Bt _ := 1
  lev _ _ := 0
  S := 1
  N := 1
  occ _ _ := some 0
  arm _ := 0
  Lw _ _ := 1
  isSlot _ := sl
  isBase _ := bs
  cB := 1
  Bmin := 1
  Λ _ _ := 1000
  AB := Pool.P0181.Tests.cst
  σA := Unit
  sA0 := ()
  draw _ _ _ := none
  updA _ _ _ _ _ := ()

/-- Loss sequence: arm 0 always has loss 1, arm 1 loss 0. -/
def ℓ0 : LossSeq 2 := fun _ i => decide (i = 0)

/-- **Information leak through the pool.** At round 0 the position is an exploitation position and the play is
BASE's arm 1, yet copy 0's data after round 0 equal arm 0's loss (1), which was never played. -/
theorem leak_pool (ω : ℕ → RC (parX false false)) :
    play (parX false false) ℓ0 ω (fun _ => true) (fun _ _ _ _ _ => false) 0 = 1 ∧
      (pool (parX false false) ℓ0 ω (fun _ => true) (fun _ _ _ _ _ => false) 1).est 0 1 = 1 := by
  refine ⟨by simp [play, armOf, algCh, bAct, Pool.P0181.Tests.cst], ?_⟩
  simp [pool, Pool.P0156.gRun, Pool.P0156.zUpd, Pool.P0156.zIncr, Pool.P0156.gStep, Lz, ℓ0,
    Pool.P0065.startPools, Pool.P0065.sample, Pool.P0065.inherit, Pool.P0065.newAtT, Pool.P0095.members]

/-- **Information leak through BASE.** With a position that is both a slot and a BASE position, copy 0 occupies
it and is played (arm 0), but BASE's estimate records the loss of BASE's own action, arm 1 (loss 0 here; with
`ℓ1` below it records 1), which was not played. -/
def ℓ1 : LossSeq 2 := fun _ i => decide (i = 1)

theorem leak_base (ω : ℕ → RC (parX true true)) :
    play (parX true true) ℓ1 ω (fun _ => true) (fun _ _ _ _ _ => false) 0 = 0 ∧
      Bh (parX true true) ℓ1 ω 1 = 1 := by
  refine ⟨?_, by simp [Bh, bAct, ℓ1, Pool.P0181.Tests.cst]⟩
  simp [play, slotOcc, armOf, sp, pool, Pool.P0156.gRun, Pool.P0065.startPools, Pool.P0065.sample,
    Pool.P0065.inherit, Pool.P0065.newAtT, Pool.P0095.members]

end Ev

```
Author (round 1): [fixed] Added the well-formedness fields occ_slot, occ_mem, slot_base and draw_mem to Par. Both leak_pool (exploitation position with an occupant) and leak_base (position both slot and BASE) are now excluded: their instances cannot prove occ_slot and slot_base respectively.
Reviewer A (round 1): resolved — occ_slot and slot_base exclude both leak_pool and leak_base.
Reviewer B (round 1): resolved — Par now has occ_slot (occ V y = some x → isSlot y), so the pool credits an occupant only on slot positions, where play is that occupant's arm (or BASE for a retired one, whose data get the fake +1, no loss read); my and the other leak instances no longer typecheck as Par. Checked in Proc.lean lines 58–64; parO shows the fields are satisfiable with an occupied slot.
Reviewer C (round 1): resolved — Par now has occ_slot (occ V y = some x → isSlot y = true) and slot_base (isSlot y → isBase y = false) as fields (Proc.lean, checked). The pool credits an occupant only on slot positions, where the play is that occupant's arm (or BASE's for a retired one, whose data get the fake +1 and read no loss); BASE and B̂ update only on BASE positions, where the play is BASE's action. The leak instances (mine, A's, B's) no longer typecheck as Par, and Tests.parO shows the fields are satisfiable with an occupied slot. My Evidence/Leak.lean no longer compiles (missing fields), as expected.

### Issue C2 (reviewer C, severity minor)
Location: Proc.lean / Pool.P0181.sB, bAct, bPol, play_update
Problem: BASE's rules are always applied at round index 0 (AB.act 0, AB.upd 0). For a P0050 CoinAlg whose rules depend on t this is not BASE's run (its k-th update should see its own clock). The intended BASE is homogeneous (P0166 §1.2), but no hypothesis or Lean-level statement records this; a docstring sentence in the Lean or a homogeneity predicate is needed so downstream users do not instantiate a clocked BASE.
Author (round 1): [fixed] Par's docstring and PR.md now say that BASE's rules are always applied at round index 0. That is BASE's own run only for a homogeneous BASE (P0173's CoinHom), which is the intended use, and downstream statements must assume it. Limitations says that Par admits a clocked BASE but does not run it with its own clock. I did not add a CoinHom field, because P0181 proves nothing that needs it and the homogeneity predicate lives in P0173.
Reviewer A (round 1): resolved — The Lean docstring (line 29) states that BASE's rules are applied at round index 0, which is BASE's own run only for a homogeneous BASE, so downstream users must assume homogeneity. Acceptable for a definition PR that proves nothing depending on it.
Reviewer B (round 1): resolved — Docstring states BASE's rules are applied at round index 0, i.e. BASE's own run only for a homogeneous BASE; nothing proved here depends on it, and downstream must assume homogeneity.
Reviewer C (round 1): resolved — The Par docstring states that BASE's rules are applied at round index 0, which is BASE's own run only for a homogeneous BASE (P0173's CoinHom), so downstream users must assume homogeneity. Nothing proved in P0181 depends on it.

### Issue C3 (reviewer C, severity minor)
Location: Tests.lean
Problem: All test instances have occ := none and Lw := 0, so no test exercises a member being played on an occupied slot, the pool data, or a retirement by rhZ (the core of the definition). A positive control with an occupied slot (play = member's arm, data += S·Lw·ℓ) and one where rhZ fires would show the definition behaves as intended; slot_empty is a unit test of the empty case, not a negative control of a main statement.
Author (round 1): [fixed] New tests on parO (occupied slot, Lw = 1, Λ = -1): slot_member (the member is played; its data gain S·Lw·ℓ of the played arm), retire_fires (rhZ fires at the end of round 0, so the copy is in aux at round 1) and retired_not_played (negative control: round 1's slot plays BASE's arm 1, not the retired copy's). slot_empty is now described as a unit test of the empty case, not as a negative control.
Reviewer A (round 1): resolved — parO tests cover an occupied slot, nonzero Lw, a firing retirement (Λ = −1) and the retired-slot play.
Reviewer B (round 1): resolved — Gate report shows parO with an occupied slot: slot_member (play = member's arm 0, data after round 0 = loss of the played arm), retire_fires (rhZ fires, copy in aux at round 1), retired_not_played (retired slot plays BASE's arm).
Reviewer C (round 1): resolved — Tests.parO (occupied slot, Lw = 1, Λ = −1): slot_member (the member's arm is played and its data equal the played arm's loss), retire_fires (rhZ fires, the copy is in aux at round 1) and retired_not_played (the retired slot plays BASE's arm). Checked in Tests.lean and in the gate statements. slot_empty is no longer called a negative control.

### Issue C4 (reviewer C, severity major)
Location: Proc.lean / Pool.P0181.Par (pool, sB, Bh); PR.md Design and Limitations
Problem: Carried over from step 1, now checked against the description: the description presents position kinds as a partition and member data as importance-weighted observations of played arms, but Par allows occ to place members on exploitation/BASE positions and a position to be both isSlot and isBase. The process then records losses of arms that were not played (Evidence/Leak.lean: leak_pool, leak_base), i.e. it is not a single-query process in general. This is not listed as a limitation. Fix: add a well-formedness predicate (∀ V y x, occ V y = some x → isSlot y; ∀ y, ¬(isSlot y ∧ isBase y)) as Par fields or a Prop to be assumed downstream, plus a sentence in PR.md.
Evidence Evidence/Leak.lean: does NOT compile (or was refused): ning: Pool/P0181/EvC4.lean:59:24: This simp argument is unused:
  Pool.P0065.newAtT

Hint: Omit it from the simp argument list.
  [apply] simp [play, slotOcc, armOf, sp, pool, Pool.P0156.gRun, Pool.P0065.startPools, Pool.P0065.sample,
    Pool.P0065.inherit, Pool.P0095.members]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
warning: Pool/P0181/EvC4.lean:59:43: This simp argument is unused:
  Pool.P0095.members

Hint: Omit it from the simp argument list.
  [apply] simp [play, slotOcc, armOf, sp, pool, Pool.P0156.gRun, Pool.P0065.startPools, Pool.P0065.sample,
    Pool.P0065.inherit, Pool.P0065.newAtT]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
Some required targets logged failures:
- Pool.P0181.EvC4
error: build failed

```lean
-- evidence: other Ev.leak_pool
import Pool.P0181.Proc
import Pool.P0181.Tests

open Pool.P0001 Pool.P0050 Pool.P0181

namespace Ev

/-- Like P0181's test instance, but `occ` puts copy 0 on the single position, which is an EXPLOITATION position
(`isSlot = isBase = false`), with weight `Lw = 1`. ALG always chooses the BASE meta-arm (arm 1). -/
noncomputable abbrev parX (sl bs : Bool) : Par 2 (Fin 1) where
  E _ := 0
  thr0 _ := 0
  θ := 0
  R := 1
  K := 1
  D := 1
  Lv := 1
  Bt _ := 1
  lev _ _ := 0
  S := 1
  N := 1
  occ _ _ := some 0
  arm _ := 0
  Lw _ _ := 1
  isSlot _ := sl
  isBase _ := bs
  cB := 1
  Bmin := 1
  Λ _ _ := 1000
  AB := Pool.P0181.Tests.cst
  σA := Unit
  sA0 := ()
  draw _ _ _ := none
  updA _ _ _ _ _ := ()

/-- Loss sequence: arm 0 always has loss 1, arm 1 loss 0. -/
def ℓ0 : LossSeq 2 := fun _ i => decide (i = 0)

/-- **Information leak through the pool.** At round 0 the position is an exploitation position and the play is
BASE's arm 1, yet copy 0's data after round 0 equal arm 0's loss (1), which was never played. -/
theorem leak_pool (ω : ℕ → RC (parX false false)) :
    play (parX false false) ℓ0 ω (fun _ => true) (fun _ _ _ _ _ => false) 0 = 1 ∧
      (pool (parX false false) ℓ0 ω (fun _ => true) (fun _ _ _ _ _ => false) 1).est 0 1 = 1 := by
  refine ⟨by simp [play, armOf, algCh, bAct, Pool.P0181.Tests.cst], ?_⟩
  simp [pool, Pool.P0156.gRun, Pool.P0156.zUpd, Pool.P0156.zIncr, Pool.P0156.gStep, Lz, ℓ0,
    Pool.P0065.startPools, Pool.P0065.sample, Pool.P0065.inherit, Pool.P0065.newAtT, Pool.P0095.members]

/-- **Information leak through BASE.** With a position that is both a slot and a BASE position, copy 0 occupies
it and is played (arm 0), but BASE's estimate records the loss of BASE's own action, arm 1 (loss 0 here; with
`ℓ1` below it records 1), which was not played. -/
def ℓ1 : LossSeq 2 := fun _ i => decide (i = 1)

theorem leak_base (ω : ℕ → RC (parX true true)) :
    play (parX true true) ℓ1 ω (fun _ => true) (fun _ _ _ _ _ => false) 0 = 0 ∧
      Bh (parX true true) ℓ1 ω 1 = 1 := by
  refine ⟨?_, by simp [Bh, bAct, ℓ1, Pool.P0181.Tests.cst]⟩
  simp [play, slotOcc, armOf, sp, pool, Pool.P0156.gRun, Pool.P0065.startPools, Pool.P0065.sample,
    Pool.P0065.inherit, Pool.P0065.newAtT, Pool.P0095.members]

end Ev

```
Author (round 1): [fixed] Same as C1. The well-formedness fields are Par fields, and PR.md has a new design bullet and a limitation line on them.
Reviewer A (round 1): resolved — Same as C1. The well-formedness is enforced in Par.
Reviewer B (round 1): resolved — Par now has occ_slot (occ V y = some x → isSlot y), so the pool credits an occupant only on slot positions, where play is that occupant's arm (or BASE for a retired one, whose data get the fake +1, no loss read); my and the other leak instances no longer typecheck as Par. Checked in Proc.lean lines 58–64; parO shows the fields are satisfiable with an occupied slot.
Reviewer C (round 1): resolved — Par now has occ_slot (occ V y = some x → isSlot y = true) and slot_base (isSlot y → isBase y = false) as fields (Proc.lean, checked). The pool credits an occupant only on slot positions, where the play is that occupant's arm (or BASE's for a retired one, whose data get the fake +1 and read no loss); BASE and B̂ update only on BASE positions, where the play is BASE's action. The leak instances (mine, A's, B's) no longer typecheck as Par, and Tests.parO shows the fields are satisfiable with an occupied slot.

### Issue C5 (reviewer C, severity minor)
Location: Tests.lean
Problem: Carried over: no test has an occupied slot, a nonzero data weight or a firing retirement, so the pool part of the definition is never exercised.
Author (round 1): [fixed] Same as C3: an occupied slot, a nonzero data weight and a firing retirement are now exercised.
Reviewer A (round 1): resolved — Same as C3.
Reviewer B (round 1): resolved — Gate report shows parO with an occupied slot: slot_member (play = member's arm 0, data after round 0 = loss of the played arm), retire_fires (rhZ fires, copy in aux at round 1), retired_not_played (retired slot plays BASE's arm).
Reviewer C (round 1): resolved — Tests.parO (occupied slot, Lw = 1, Λ = −1): slot_member (the member's arm is played and its data equal the played arm's loss), retire_fires (rhZ fires, the copy is in aux at round 1) and retired_not_played (the retired slot plays BASE's arm). Checked in Tests.lean and in the gate statements.


## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands