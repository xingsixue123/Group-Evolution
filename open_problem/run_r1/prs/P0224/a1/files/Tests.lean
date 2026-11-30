import Pool.P0224.True
import Pool.P0207.Tests

/-!
# Tests for P0224 (P0194's instance `par`, `wB = wE = 1/4`, with P0212's ALG)
-/

namespace Pool.P0224.Tests

open Pool.P0194 Pool.P0194.Tests Pool.P0212 Pool.P0224

/-- Unit test of the grid rounding from below: `1/2 − 1/3 ≤ ⌊3·½⌋/3`. -/
theorem floor_below : (1 : ℝ) / 2 - 1 / 3 ≤ ((⌊(3 : ℝ) * (1 / 2)⌋₊ : ℕ) : ℝ) / 3 := by
  have := floor_div_ge 3 (by norm_num) (1 / 2) (by norm_num)
  simpa using this

/-- Joint satisfiability of the probability bound and of `incrV_DA` on `par` (`N = 2`, `G = 1`, `γ = 1`,
`wE = 1/4`). -/
example (ℓ : Pool.P0001.LossSeq 2) (ωs : Fin 1 → Bool)
    (φ : ℕ → ℕ → ℕ → Fin (withAlg par 1 1 2 1 1 (1 / 4) (fun _ _ => 0)).K → Fin 1 → Bool)
    (rc0 : RC (withAlg par 1 1 2 1 1 (1 / 4) (fun _ _ => 0))) (T : ℕ) : True := by
  have hL : (withAlg par 1 1 2 1 1 (1 / 4) (fun _ _ => 0)).IsLaw := Pool.P0207.Tests.par_isLaw
  have hN : 0 < (withAlg par 1 1 2 1 1 (1 / 4) (fun _ _ => 0)).N := by decide
  have h1 := incrV_DA par 1 1 2 1 1 (1 / 4) (fun _ _ => 0) ℓ ωs φ rc0 hL hN one_pos (by norm_num) (by norm_num)
    (by norm_num)
  have h2 := prob_not_goodDA par 1 1 2 1 1 (1 / 4) (fun _ _ => 0) ℓ ωs φ rc0 hL hN one_pos (by norm_num)
    (by norm_num) (by norm_num) (Lc := 5) (by norm_num) T
  trivial

/-- `htrue_run` instantiated on `par` at horizon `T = 2 ≤ 2^L` (every hypothesis except the good event discharged). -/
example (ℓ : Pool.P0001.LossSeq 2) (ωs : Fin 1 → Bool)
    (φ : ℕ → ℕ → ℕ → Fin (withAlg par 1 1 2 1 1 (1 / 4) (fun _ _ => 0)).K → Fin 1 → Bool)
    (rc0 : RC (withAlg par 1 1 2 1 1 (1 / 4) (fun _ _ => 0)))
    (ω : ℕ → RC (withAlg par 1 1 2 1 1 (1 / 4) (fun _ _ => 0)))
    (hgood : Pool.P0158.GoodV (DA par 1 1 2 1 1 (1 / 4) (fun _ _ => 0) ℓ ωs φ rc0 Pool.P0207.Tests.par_isLaw
      (by decide)) (fun _ _ => true) (fun _ => (1 + 1 / ((2 : ℕ) * 1)) / (1 / 4))
      (fun _ _ => (1 + 1 / ((2 : ℕ) * 1)) / (1 / 4)) 5 2 (Pool.P0203.pre _ ω 2)) : True := by
  have := htrue_run par 1 1 2 1 1 (1 / 4) (fun _ _ => 0) ℓ ωs φ rc0 Pool.P0207.Tests.par_isLaw (by decide) one_pos
    (by norm_num) (by norm_num) le_rfl 2 (by norm_num) ω hgood 0 2 (by norm_num) le_rfl
  trivial

end Pool.P0224.Tests
