import Pool.P0216.BConc
import Pool.P0203.Tests

/-! Tests for P0216 on P0194's test instance (`wB = 1/4`, `cB = 4`). -/

open Pool.P0001 Pool.P0050 Pool.P0194 Pool.P0194.Tests Pool.P0203

namespace Pool.P0216.Tests

/-- The instance satisfies `cB·wB = 1`, hence `cB ≥ 1`. -/
theorem cB_ge_one_par : 1 ≤ par.cB := (cB_ge_one par par_intended.1 par_intended.2.1).1

open Classical in
/-- **Non-vacuity**: the `B̂` concentration bound instantiates on P0194's test instance. -/
theorem goodB_instance (ℓ : LossSeq 2) (rc0 : RC par) (T : ℕ) :
    (∑ ω : Fin T → RC par, Pool.P0092.wgt (nuD par par_intended.1 (by decide)) ω *
      if Pool.P0158.GoodV (DB par ℓ rc0) (fun _ _ => true) (fun _ => par.cB)
        (Pool.P0158.rmax1 (fun _ => par.cB)) 1 T ω
      then (0 : ℝ) else 1) ≤ 2 * ((T : ℝ) + 1) ^ 2 * Real.exp (-1) :=
  prob_not_goodB par ℓ rc0 par_intended.1 (by decide) par_intended.2.1 one_pos T

/-- Negative control: with `cB·wB ≠ 1` (here `cB = 1`, `wB = 1/4`), `B̂` is biased and the hypothesis fails. -/
theorem hcw_fails : ({ par with cB := 1 } : ParD 2 (Fin 1)).cB * ({ par with cB := 1 } : ParD 2 (Fin 1)).wB ≠ 1 := by
  norm_num

end Pool.P0216.Tests
