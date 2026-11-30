import Pool.P0120.FOHz
import Pool.P0112.Tests
import Pool.P0065.Threads

/-! Tests for P0120. -/

namespace Pool.P0120.Tests

open Pool.P0095 Pool.P0105 Pool.P0065 Pool.P0112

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

/-- **Negative control for the width.** A record error of `13` at `s = 2`, `len = 8`, `x = 1` violates the width
`zW 2 1 8 = 12`: the inequality in `HzProp` is not vacuous. -/
example : ¬ ((13 : ℝ) ≤ zW 2 1 8) := by
  unfold zW
  rw [show ((2 : ℕ) : ℝ) * ((8 : ℕ) : ℝ) * 1 = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

open Classical in
/-- **Non-vacuity of `prob_not_hz`.** All hypotheses are discharged at `D = T = 1`, `s = 2`, `ι = Fin 1`, zero
losses, `g = 0`, uniform `ν` (instance supplied by a reviewer). -/
example (θ : ℝ) (R K : ℕ) (ωs : Fin 1 → Bool) (φ : ℕ → ℕ → ℕ → Fin K → Fin 1 → Bool)
    (ν : PMF (Fin 2)) (hν : ∀ z, (ν z).toReal = 1 / ((2 : ℕ) : ℝ)) :
    ∑ yy : Fin 1 → Fin 2, Pool.P0092.wgt ν yy *
      (if (∀ u < 1, (Vat (fun _ => 0) (fun _ => 0) θ R K 1 2 (fun _ => 1) (fun _ _ => 0) 2 (fun _ _ => 0)
            (occSort 2) ωs φ (extY 2 yy) u).card + 1 ≤ 2) ∧
          ¬ HzProp (fun _ => 0) (fun _ => 0) θ R K 1 2 (fun _ => 1) (fun _ _ => 0) 2 (fun _ _ => 0)
            (fun _ _ => 0) ωs φ 1 (fun _ => 0) 1 (extY 2 yy) then 1 else 0) ≤
        ((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) + 1) * Real.exp (-1) := by
  have hB : BtHyp 1 (fun _ => 1) := ⟨by norm_num, fun _ => by norm_num, fun r hr => by omega, rfl⟩
  have h := prob_not_hz (ι := Fin 1) (fun _ => 0) (fun _ => 0) θ R K 1 2 (fun _ => 1) (fun _ _ => 0) 2
    (fun _ _ => 0) hB (by norm_num) (fun _ _ => by norm_num) (T := 1) (by simp) (fun _ _ => 0)
    (fun j a _ _ ha => by omega) (fun j a hj _ _ => by simp at hj; omega) ωs φ (fun _ => 0)
    (fun _ _ _ _ _ _ => rfl) (fun _ _ => le_rfl) (fun _ _ => by norm_num) ν hν (x := 1) (by norm_num)
  convert h using 4

/-- **The bridge is usable.** In the zero-loss case, `hz_closed_of_hzProp` turns `HzProp` into the closed-form `hz`
of P0112's `run_bound_FO_closed` (with `za = 2√(s·x)`, `zb = 2s·x`). -/
example {ι : Type*} [LinearOrder ι] [Fintype ι] (E thr0 : ι → ℕ) (θ : ℝ) (R K D Lv : ℕ) (Bt : ℕ → ℕ)
    (lev : ℕ → ℕ → ℕ) (s : ℕ) (cstar : ℕ → ℕ → ι) (ωs : ι → Bool) (φ : ℕ → ℕ → ℕ → Fin K → ι → Bool)
    (T : ℕ) {x : ℝ} (hx : 0 ≤ x) (y : ℕ → Fin s) :
    ∀ τ r e, Bt r ∣ τ → τ < T → r < D →
      evFO E thr0 θ R K D Lv Bt lev s (fun _ _ => 0) T cstar ωs φ y τ r = some e →
      recData E thr0 θ R K D Lv Bt lev s (fun _ _ => 0) cstar ωs φ y r τ e -
        recData E thr0 θ R K D Lv Bt lev s (fun _ _ => 0) cstar ωs φ y r τ τ - ∑ u ∈ Finset.Ico τ e, (0 : ℝ) ≤
          (2 * Real.sqrt (s * x)) * Real.sqrt ((e - τ : ℕ) : ℝ) + 2 * s * x := by
  refine hz_closed_of_hzProp E thr0 θ R K D Lv Bt lev s (fun _ _ => 0) cstar ωs φ T (fun _ => 0) hx y ?_
  intro τ r e _ _ _ _
  unfold Pool.P0112.recData
  have hz : 0 ≤ zW s x (e - τ) := by unfold zW; positivity
  split_ifs <;> simp [Pool.P0112.Tests.Chat_zero, hz]

end Pool.P0120.Tests
