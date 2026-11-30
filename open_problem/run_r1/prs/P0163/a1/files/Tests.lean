import Pool.P0163.MultiSlot

/-! Tests for multi-slot layouts. -/

namespace Pool.P0163.Tests

open Finset Pool.P0070 Pool.P0163

/-- `x` holds two slots, `y` one: `[x, x, y]`. -/
def oA : Fin 3 → Option Bool := ![some true, some true, some false]
/-- The same holdings in another order: `[y, x, x]`. -/
def oB : Fin 3 → Option Bool := ![some false, some true, some true]
/-- Different holdings: `[x, y, y]`. -/
def oC : Fin 3 → Option Bool := ![some true, some false, some false]

/-- Positive control: same holdings, so multi-compatible, hence related by a slot permutation. -/
theorem mcompat_AB : MCompat oA oB := by
  let π : Equiv.Perm (Fin 3) := ⟨![2, 0, 1], ![1, 2, 0], by decide, by decide⟩
  exact mcompat_of_perm oA oB π (by decide)

example : ∃ τ : Equiv.Perm (Fin 3), ∀ y, oA (τ y) = oB y := exists_perm_m oA oB mcompat_AB

/-- **P0070's one-slot `Compat` cannot express this**: a layout with a two-slot occupant is not even compatible with
itself. -/
theorem not_compat_AA : ¬ Compat oA oA := by
  intro h
  have := h.injA 0 1 true rfl rfl
  exact absurd this (by decide)

/-- Negative control: different holdings are not multi-compatible (`x` holds 2 slots in `oA`, 1 in `oC`). -/
theorem not_mcompat_AC : ¬ MCompat oA oC := by
  classical
  intro h
  have h1 := h (some true)
  have eA : (univ.filter (fun y => oA y = some true)) = {0, 1} := by
    ext y; fin_cases y <;> simp only [Finset.mem_filter, Finset.mem_univ, true_and] <;> decide
  have eC : (univ.filter (fun y => oC y = some true)) = {0} := by
    ext y; fin_cases y <;> simp only [Finset.mem_filter, Finset.mem_univ, true_and] <;> decide
  rw [Finset.filter_congr_decidable, eA] at h1
  rw [Finset.filter_congr_decidable, eC] at h1
  simp at h1

end Pool.P0163.Tests
