import Pool.P0105.FOConc

/-! Tests for P0105: the hypotheses of the main theorems are satisfiable, and a negative control for the gate. -/

namespace Pool.P0105.Tests

open scoped ENNReal
open Pool.P0095

/-- The uniform-slot hypothesis `hν` is satisfiable for every `s > 0`. -/
theorem exists_uniform (s : ℕ) [NeZero s] : ∃ ν : PMF (Fin s), ∀ z, (ν z).toReal = 1 / s := by
  refine ⟨PMF.ofFintype (fun _ => (s : ℝ≥0∞)⁻¹) ?_, fun z => ?_⟩
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by simp [NeZero.ne s]) (by simp)
  · simp [PMF.ofFintype_apply, ENNReal.toReal_inv]

/-- Both occupancy rules satisfy the layout hypothesis. -/
example : SlotSum 3 (occSort (ι := ℕ) 3) ∧ SlotSum 3 (occLast (ι := ℕ) 3 0) :=
  ⟨slotSum_occSort 3, slotSum_occLast 3 0⟩

/-- **Negative control: why the gate `|V| ≤ s` is needed.** With `s = 1` slot and members `{0, 1}` (overflow), the
entry-order layout shows only copy `0`; the UNGATED error increment of copy `1` (unit loss) has mean `-1`, not `0`. -/
example : ∑ z : Fin 1, (1 / (1 : ℝ)) *
    ((if occSort 1 (Finset.range 2) z = some 1 then (1 : ℝ) * 1 else 0) - (if 1 ∈ Finset.range 2 then 1 else 0)) =
      -1 := by
  have h1 : occSort 1 (Finset.range 2) 0 = some 0 := by
    unfold occSort; rw [Finset.sort_range]; simp
  rw [Fin.sum_univ_one, h1]
  simp

/-- `fo_cert_conc` applies on a concrete instance: two copies, one thread, two levels (`lev = 0`, so
`lev + 1 < Lv`), two slots, unit losses, copy `0` never sampled. -/
example (E thr0 : Fin 2 → ℕ) (θ : ℝ) (R K : ℕ) (Bt : ℕ → ℕ) (ωs : Fin 2 → Bool) (hc : ωs 0 = false)
    (φ : ℕ → ℕ → ℕ → Fin K → Fin 2 → Bool) (hE : E 0 ≤ 3) (A : (Fin 5 → Fin 2) → ℕ → ℝ) : True := by
  obtain ⟨ν, hν⟩ := exists_uniform 2
  have := fo_cert_conc (E := E) (thr0 := thr0) (θ := θ) (R := R) (D := 1) (Lv := 2) (Bt := Bt)
    (lev := fun _ _ => 0) (by norm_num) (by norm_num) (fun _ _ => by norm_num) 2 (fun _ _ => 1)
    (fun _ _ => by norm_num) (fun _ _ => le_rfl) ν hν (φ := φ) hc (e := 3) (T := 5) hE (by norm_num) A 0 0
    le_rfl le_rfl (x := 1) (by norm_num) (by norm_num)
  trivial

end Pool.P0105.Tests
