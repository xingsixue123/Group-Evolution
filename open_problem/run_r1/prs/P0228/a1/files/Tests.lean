import Pool.P0228.ExpD
import Pool.P0223.Tests

/-! Tests for the expectation step on `parΛ` (P0223's test instance: one copy, one thread, rate 1/2, `Λ = 1`,
`wB = wE = 1/4`, `cB = 4`). -/

open Finset Pool.P0001 Pool.P0050 Pool.P0194 Pool.P0203 Pool.P0223.Tests

namespace Pool.P0228.Tests

theorem isLaw_parΛ : parΛ.IsLaw := Pool.P0203.Tests.isLaw_parL

/-- Positive control: the round-coin path weights sum to one on the instance. -/
theorem sum_pw_parΛ (T : ℕ) : ∑ ω : Fin T → RC parΛ, Pool.P0202.pw (wR parΛ) ω = 1 :=
  Pool.P0228.sum_pw parΛ isLaw_parΛ (by norm_num) T

/-- The parameter hypotheses of `slot_expect` hold on the instance (`cB·wB = 1`, `x ≤ 1`, `Bmin > 0`, `Λ ≥ 0`, …):
the theorem instantiates with every remaining argument a free parameter (`v = 0`, `ρ₀ = c = 0`, any slack `r`). -/
example (ℓ : LossSeq 2) (φ : ℕ → ℕ → ℕ → Fin parΛ.K → Fin 1 → Bool) (rc₀ : RC parΛ) (T : ℕ) (hT : 1 ≤ T)
    (r : Fin 1 → ℕ → ℝ) :=
  Pool.P0228.slot_expect parΛ ℓ (fun _ => true) φ (by norm_num) (by norm_num) (fun _ _ => by norm_num) rc₀
    isLaw_parΛ (by norm_num) T hT (L := 1) one_pos (by norm_num) layOK_parΛ (fun _ => by norm_num)
    (fun _ => by norm_num) (fun i j _ => le_of_eq (by congr 1)) (by norm_num) (fun _ _ => by norm_num)
    (fun _ => 0) 0 0 (fun _ => le_rfl) le_rfl le_rfl r

/-- Negative control for `hcw` (`cB·wB = 1`, needed by P0216's `B̂` bound): with `cB = 1` it fails. -/
theorem hcw_fails_one : ({ parΛ with cB := 1 } : ParD 2 (Fin 1)).cB * ({ parΛ with cB := 1 } : ParD 2 (Fin 1)).wB ≠ 1 := by
  norm_num

end Pool.P0228.Tests
