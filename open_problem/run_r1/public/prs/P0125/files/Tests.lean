import Pool.P0125.Homog

/-! Tests for P0125: scaling the data alone DOES change covers (negative control); scaling data and margin
together does not. -/

namespace Pool.P0125.Tests

open Pool.P0030

/-- Two copies entering at `0`; copy `0` loses `3/4` per unit, copy `1` nothing. -/
noncomputable def C2 : Fin 2 → ℕ → ℝ := fun f u => if f = 0 then 3 / 4 * u else 0

theorem covered_C2 : Covered (fun _ : Fin 2 => 0) C2 1 1 {0} 1 1 := by
  refine ⟨[0], le_rfl, by simp, ⟨le_rfl, zero_le_one⟩, ?_⟩
  simp [pieceSum, Lint, C2]
  norm_num

/-- **Negative control:** doubling the data but not the margin destroys the cover. -/
theorem not_covered_sc2 : ¬ Covered (fun _ : Fin 2 => 0) (sc 2 C2) 1 1 {0} 1 1 := by
  rintro ⟨ch, hlen, hmem, hok, hle⟩
  match ch, hlen, hmem, hok, hle with
  | [], _, _, hok, _ => exact hok
  | [f], _, hmem, _, hle =>
    have hf : f = 0 := by simpa using hmem f (List.mem_singleton_self f)
    subst hf
    simp [pieceSum, Lint, sc, C2] at hle
    norm_num at hle

/-- Doubling both keeps the cover (`covered_sc`). -/
example : Covered (fun _ : Fin 2 => 0) (sc 2 C2) 1 (2 * 1) {0} 1 1 :=
  (covered_sc (fun _ : Fin 2 => 0) 1 C2 (by norm_num) 1 {0} 1 1).2 covered_C2

end Pool.P0125.Tests
