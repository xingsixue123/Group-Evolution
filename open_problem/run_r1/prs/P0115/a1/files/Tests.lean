import Pool.P0115.FOFreed

/-! Tests for P0115. -/

namespace Pool.P0115.Tests

open Pool.P0105

/-- A concrete slot process: one copy, one slot, always present and always in slot `0`. -/
def Vf1 : (u : ℕ) → (Fin u → Fin 1) → Finset (Fin 1) := fun _ _ => {0}
def ocf1 : (u : ℕ) → (Fin u → Fin 1) → Fin 1 → Option (Fin 1) := fun _ _ _ => some 0

theorem layout1 : SlotLayout 1 Vf1 ocf1 := by
  intro u h _ g _
  simp [Vf1, ocf1]

/-- **Positive control:** `errIncr_freedman` applies to the concrete process (`κ = 1`, unit losses, unit weights):
`P(Σ errIncr − T ≥ x) ≤ e^{−x}`. Here the observation is deterministic and every increment is `0`. -/
example (ν : PMF (Fin 1)) (hν : ∀ z, (ν z).toReal = 1 / (1 : ℕ)) (T : ℕ) (x : ℝ) :
    Pool.P0092.probGe ν T (fun ω => Pool.P0092.runSum (errIncr 1 (fun _ _ => 1) Vf1 ocf1 (fun _ _ => 1)) T ω -
      1 * ∑ u ∈ Finset.range T, ((1 : ℕ) : ℝ) * ∑ x' : Fin 1, ((fun _ _ => (1 : ℝ)) u x') ^ 2) (x / 1) ≤
      Real.exp (-x) :=
  errIncr_freedman 1 (fun _ _ => 1) Vf1 ocf1 ν hν layout1 (fun _ _ => zero_le_one) (fun _ _ => le_rfl)
    (fun _ _ => 1) (fun _ _ => zero_le_one) (fun _ _ => le_rfl) one_pos (by norm_num) T x

/-- The second-moment bound on the concrete process: the increment is `0`, so its second moment `0 ≤ s·Σw² = 1`. -/
example (u : ℕ) (h : Fin u → Fin 1) :
    ∑ z : Fin 1, (1 / ((1 : ℕ) : ℝ)) * errIncr 1 (fun _ _ => 1) Vf1 ocf1 (fun _ _ => 1) u (Fin.snoc h z) ^ 2 ≤
      ((1 : ℕ) : ℝ) * ∑ x : Fin 1, ((fun _ _ => (1 : ℝ)) u x) ^ 2 :=
  errIncr_sq 1 (fun _ _ => 1) Vf1 ocf1 layout1 (fun _ _ => by norm_num) (fun _ _ => 1) u h

/-- The tuning inequality at `s = 2`, `len = 8`, `x = 1`: `κ = min (1/2) (1/4) = 1/4` and
`κ·s·len + x/κ = 4 + 4 = 8 ≤ 2·√16 + 4 = 12`. -/
example : min (1 / (2 : ℝ)) (Real.sqrt (1 / (2 * 8))) * (2 * 8) + 1 / min (1 / (2 : ℝ)) (Real.sqrt (1 / (2 * 8))) ≤
    2 * Real.sqrt (2 * 8 * 1) + 2 * 2 * 1 :=
  (tune_le (sR := 2) (len := 8) (x := 1) (by norm_num) (by norm_num) (by norm_num)).2.2

end Pool.P0115.Tests
