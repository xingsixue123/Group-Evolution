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

/-- **The law identity with a genuinely multi-slot pair** (C2): processes that observe the content of a uniform slot
of `oA = [x, x, y]` or of `oB = [y, x, x]` (state = the list of contents seen) have the same final law. -/
theorem law_multislot (T : ℕ) (f : List (Option Bool) → ℝ) :
    ∑ ω, wR (fun yz : Fin 3 × Unit => (fun _ => (1 : ℝ)) yz.2 / (3 : ℕ)) ω *
        f (run (fun _ st yz => (fun _ st o _ => o :: st : ℕ → List (Option Bool) → Option Bool → Unit →
          List (Option Bool)) 0 st ((fun _ => oB) st yz.1) yz.2) [] T ω) =
      ∑ ω, wR (fun yz : Fin 3 × Unit => (fun _ => (1 : ℝ)) yz.2 / (3 : ℕ)) ω *
        f (run (fun _ st yz => (fun _ st o _ => o :: st : ℕ → List (Option Bool) → Option Bool → Unit →
          List (Option Bool)) 0 st ((fun _ => oA) st yz.1) yz.2) [] T ω) :=
  sum_run_slots_m (fun _ => 1) (fun _ st o _ => o :: st) (fun _ => oA) (fun _ => oB) (fun _ => mcompat_AB) [] T f

/-- The blow-up of a one-slot layout is genuinely multi-slot: each occupant of `[x, y]` holds two of four slots, and
the blown-up layout is not `Compat` with itself. -/
theorem blowup_not_compat : ¬ Compat (blowup 2 (![some true, some false] : Fin 2 → Option Bool))
    (blowup 2 (![some true, some false] : Fin 2 → Option Bool)) := by
  intro h
  have := h.injA 0 1 true (by decide) (by decide)
  exact absurd this (by decide)

end Pool.P0163.Tests
