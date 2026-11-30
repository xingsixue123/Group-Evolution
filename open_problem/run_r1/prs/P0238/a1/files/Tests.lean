import Pool.P0238.Count
import Pool.P0222.Tests

/-! Tests for the count bounds. -/

open Finset Pool.P0001 Pool.P0194 Pool.P0203 Pool.P0203.Tests Pool.P0208.Tests

namespace Pool.P0238.Tests

/-- `lenOf` at the coarsest thread is the horizon. -/
theorem lenOf_zero (Θn T : ℕ) (Bt : ℕ → ℕ) : Pool.P0238.lenOf Θn T Bt 0 = T := rfl

/-- `lenOf` at thread `1` with `Θn = 2` and epochs `Bt ≡ 3`: occupancy of threads 1 and 2, `3 + 3 = 6`. -/
theorem lenOf_one : Pool.P0238.lenOf 2 100 (fun _ => 3) 1 = 6 := by decide

/-- The constant `rmax1` bound on an instance: `rmax1 (fun _ => 4) 0 5 ≤ max 1 4 = 4`. -/
theorem rmax1_const_instance : Pool.P0158.rmax1 (fun _ => (4 : ℝ)) 0 5 ≤ 4 := by
  have := Pool.P0238.rmax1_const_le (c := (4 : ℝ)) (by norm_num) 0 5
  simpa using this

/-- **Non-vacuity of `restD_le`'s parameter hypotheses** on P0203's `parL` (one copy, one thread, rate `1/2`;
P0222's occupancy parameters; margins `Λ = −1 ≤ Λbar ≡ 0`; slacks `r ≡ 0`). -/
example (ℓ : LossSeq 2) (ω : ℕ → RC parL) (φ : ℕ → ℕ → ℕ → Fin parL.K → Fin 1 → Bool) (T : ℕ) :=
  Pool.P0238.restD_le parL ℓ (fun _ => true) φ (by norm_num) (by norm_num) (fun _ _ => by norm_num) ω T
    layOK_parL (fun _ _ => fits_parL _) (L := 1) (xmin := 1 / 2) (M := 2) (ρ := 1) (nn := 1) (TT := 1) (Θ := 0)
    (by norm_num) (by norm_num) (by norm_num) (fun _ => by show (1 / 2 : ℝ) ≤ 1 / 2; exact le_rfl) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (fun _ => by norm_num) (fun i _ => by norm_num)
    (by simp [Pool.P0191.xrN])
    (fun i hi => by
      have : ¬ i < parL.D := by show ¬ i < 1; omega
      simp [Pool.P0191.xrN, this])
    0 (fun _ => by show (0 : ℕ) ≤ 0; exact le_rfl) (by norm_num) (by norm_num) (fun _ => 0) (fun _ => le_rfl)
    (fun _ _ _ => le_rfl) (fun _ _ => by show (-1 : ℝ) ≤ 0; norm_num) (fun _ => 0) 0 0 le_rfl le_rfl
    (fun _ _ => 0) 0 le_rfl (fun _ _ => le_rfl)

end Pool.P0238.Tests
