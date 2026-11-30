import Pool.P0148.Cert

/-! # Tests for the Design Z certificates -/

open Finset

namespace Pool.P0148.Tests

open Pool.P0030 Pool.P0061 Pool.P0148

/-- Two copies, both entering at `0`: copy `0` (the comparator) and copy `1` (the chain member). -/
def E0 : Fin 2 → ℕ := fun _ => 0

/-- Comparator bad (loss `1`), member perfect (loss `0`). -/
def ℓg : ℕ → Fin 2 → ℝ := fun _ f => if f = 0 then 1 else 0

lemma cov_g : Covered E0 (cumL ℓg) 2 0 {1} 0 1 := by
  refine ⟨[1], le_rfl, by simp, ⟨le_rfl, by simp [E0]⟩, ?_⟩
  simp [pieceSum, Lint, cumL, ℓg, E0]

/-- Positive control: every hypothesis of `cover_cert` holds on a concrete instance (exact data, the
learner on the perfect member); the conclusion is `-2 ≤ 0`. -/
theorem cover_cert_instance :
    ∑ u ∈ Ico (E0 0) 2, ((fun _ => (0 : ℝ)) u - ℓg u 0) ≤
      0 + (1 : ℕ) * (0 + 0 + 0) + 0 + 0 + ∑ u ∈ Ico (E0 0) 2, (fun _ => (0 : ℝ)) u :=
  cover_cert E0 2 ℓg ℓg ℓg (fun _ => 0) (fun _ => 0) (fun _ => 0) le_rfl le_rfl le_rfl
    (Pres := fun f => f = 1)
    (fun f hf s s' _ _ _ _ => by subst hf; simp [ℓg])
    (fun f _ s s' _ _ _ _ => by simp)
    (fun f _ s s' _ _ _ _ => by simp)
    (fun f hf => by simpa using hf) cov_g (by simp) (by simp)

/-- Comparator perfect (true loss `0`) but its slot estimate says `1`; member with loss `1`. -/
def ℓb : ℕ → Fin 2 → ℝ := fun _ f => if f = 0 then 0 else 1
def db : ℕ → Fin 2 → ℝ := fun _ _ => 1

lemma cov_b : Covered E0 (cumL db) 2 0 {1} 0 1 := by
  refine ⟨[1], le_rfl, by simp, ⟨le_rfl, by simp [E0]⟩, ?_⟩
  simp [pieceSum, Lint, cumL, db, E0]

/-- Negative control (the slot upper tail `hup` is needed): with `d = db` every other hypothesis of
`cover_cert` holds (learner on the member, `A = Atrue = 1`), the comparator is covered (`cov_b`), but
the conclusion fails, because the comparator's slot estimate overestimates its true loss by `2 > W = 0`. -/
theorem hup_needed :
    (∑ u ∈ Ico (E0 0) 2, db u 0 > ∑ u ∈ Ico (E0 0) 2, ℓb u 0 + 0) ∧
    ¬ (∑ u ∈ Ico (E0 0) 2, ((fun _ => (1 : ℝ)) u - ℓb u 0) ≤
      0 + (1 : ℕ) * (0 + 0 + 0) + 0 + 0 + ∑ u ∈ Ico (E0 0) 2, (fun _ => (0 : ℝ)) u) := by
  constructor
  · simp [db, ℓb, E0]
  · simp [ℓb, E0]

end Pool.P0148.Tests
