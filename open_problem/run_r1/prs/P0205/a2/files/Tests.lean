import Pool.P0205.Locality
import Pool.P0194.Tests

/-!
# Tests for the locality lemmas

On P0194's test process (`Pool.P0194.Tests.par`: one copy entering at round `0`, one slot holding it when it is a
member, constant BASE on arm `1`), with every round a slot round (`ωS`):
* `filter_irrelevant` (positive control): `play_congr_s` at round `0` applies to ANY two filter-coin families, so the play
  at round `0` does not read the filter bits of unit `0`.
* `agreeS_not_enough` (negative control, boundary of `AgreeS'`): the sampling vectors `true` and `false` satisfy
  `AgreeS` at round `0` (no copy enters before `0`, no unit before `0`), yet the plays at round `0` differ (the sampled
  member's arm `0` vs BASE's arm `1`). So the extra clause of `AgreeS'` (copies entering AT round `u`) is needed.
-/

open Pool.P0001 Pool.P0194 Pool.P0194.Tests

namespace Pool.P0205.Tests

/-- Every round is a slot round of the single slot. -/
noncomputable def ωS : ℕ → RC par := fun _ => (some (some ⟨0, 0⟩), 0, (), ())

theorem filter_irrelevant (ℓ : LossSeq 2) (ωs : Fin 1 → Bool) (φ φ' : ℕ → ℕ → ℕ → Fin par.K → Fin 1 → Bool) :
    play par ℓ ωS ωs φ 0 = play par ℓ ωS ωs φ' 0 :=
  play_congr_s ℓ ωS ⟨⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ h => absurd h (Nat.not_lt_zero _)⟩,
    fun _ _ => rfl⟩

theorem agreeS_not_enough (ℓ : LossSeq 2) (φ : ℕ → ℕ → ℕ → Fin par.K → Fin 1 → Bool) :
    AgreeS (P := par) (fun _ => true) (fun _ => false) φ φ 0 ∧
      play par ℓ ωS (fun _ => true) φ 0 ≠ play par ℓ ωS (fun _ => false) φ 0 := by
  refine ⟨⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ => rfl⟩, ?_⟩
  rw [(slot_member ℓ ωS φ rfl).1, slot_unsampled ℓ ωS φ rfl]
  decide

end Pool.P0205.Tests
