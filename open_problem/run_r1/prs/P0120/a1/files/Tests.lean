import Pool.P0120.FOHz
import Pool.P0112.Tests

/-! Tests for P0120. -/

namespace Pool.P0120.Tests

open Pool.P0095 Pool.P0105

/-- The width at `s = 2`, `len = 8`, `x = 1`: `2√16 + 4 = 12`. -/
example : zW 2 1 8 = 12 := by
  unfold zW
  rw [show ((2 : ℕ) : ℝ) * ((8 : ℕ) : ℝ) * 1 = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

/-- **Positive control:** `HzProp` holds with zero losses (all estimates are `0`, P0112's `Chat_zero`) and
`g = 0`, for any walk, sampling, filter and slot data: the record errors are `0 ≤ zW`. -/
example {ι : Type*} [LinearOrder ι] [Fintype ι] (E thr0 : ι → ℕ) (θ : ℝ) (R K D Lv : ℕ) (Bt : ℕ → ℕ)
    (lev : ℕ → ℕ → ℕ) (s : ℕ) (cstar : ℕ → ℕ → ι) (ωs : ι → Bool) (φ : ℕ → ℕ → ℕ → Fin K → ι → Bool)
    (T : ℕ) {x : ℝ} (hx : 0 ≤ x) (y : ℕ → Fin s) :
    HzProp E thr0 θ R K D Lv Bt lev s (fun _ _ => 0) cstar ωs φ T (fun _ => 0) x y := by
  intro τ r e _ _ _ _
  unfold Pool.P0112.recData
  have hz : 0 ≤ zW s x (e - τ) := by unfold zW; positivity
  split_ifs <;> simp [Pool.P0112.Tests.Chat_zero, hz]

end Pool.P0120.Tests
