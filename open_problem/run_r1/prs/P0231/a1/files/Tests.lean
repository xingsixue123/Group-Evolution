import Pool.P0231.IXD
import Pool.P0225.Rho
import Pool.P0207.Tests

/-!
# Tests for P0231 (on P0194's test instance `par`: `wB = wE = 1/4`, one slot of weight `1/2`)
-/

namespace Pool.P0231.Tests

open Pool.P0194 Pool.P0194.Tests Pool.P0212 Pool.P0231

/-- Positive control: the exploitation rounds of `par` carry weight `wE = 1/4`. -/
theorem exploit_weight : ∑ rc : RC par, wR par rc * ((if isE par rc.1 = true then 1 else 0) * (fun _ => (1 : ℝ)) rc.2.1) =
    1 / 4 := by
  have h := Pool.P0220.sum_wR_exploit par (by decide) (fun _ => (1 : ℝ))
  convert h.trans ?_ using 1
  simp

/-- Unit test of the grid rounding: `⌊3·(1/2)⌋₊/3 = 1/3 ≤ 1/2`. -/
theorem floor_example : ((⌊(3 : ℝ) * (1 / 2)⌋₊ : ℕ) : ℝ) / 3 ≤ 1 / 2 := Pool.P0220.floor_div_le 3 (by norm_num)

theorem floor_value : ((⌊(3 : ℝ) * (1 / 2)⌋₊ : ℕ) : ℝ) / 3 = 1 / 3 := by
  have : ⌊(3 : ℝ) * (1 / 2)⌋₊ = 1 := by
    rw [Nat.floor_eq_iff (by norm_num)]; norm_num
  rw [this]; norm_num

/-- Joint satisfiability: both probability bounds instantiate on `par` with the concrete ALG and P0225's self-rounding perturbation `ρ⋆` (`ε = 1/2`) (`N = 2`, `γ = 1`,
`wE = 1/4`). -/
example (ℓ : Pool.P0001.LossSeq 2) (ωs : Fin 1 → Bool)
    (φ : ℕ → ℕ → ℕ → Fin (Pool.P0225.withAlgG par 1 1 2 1 1 (1 / 4) (Pool.P0225.ρStar 1 1 2 1 1 (1 / 4) (1 / 2))).K → Fin 1 → Bool)
    (rc0 : RC (Pool.P0225.withAlgG par 1 1 2 1 1 (1 / 4) (Pool.P0225.ρStar 1 1 2 1 1 (1 / 4) (1 / 2)))) (T : ℕ) : True := by
  have hL : (Pool.P0225.withAlgG par 1 1 2 1 1 (1 / 4) (Pool.P0225.ρStar 1 1 2 1 1 (1 / 4) (1 / 2))).IsLaw := Pool.P0207.Tests.par_isLaw
  have hN : 0 < (Pool.P0225.withAlgG par 1 1 2 1 1 (1 / 4) (Pool.P0225.ρStar 1 1 2 1 1 (1 / 4) (1 / 2))).N := by decide
  have h1 := prob_not_ixGood_all par 1 1 2 1 1 (1 / 4) (Pool.P0225.ρStar 1 1 2 1 1 (1 / 4) (1 / 2)) ℓ ωs φ rc0 hL hN one_pos (by norm_num) 5 T
  have h2 := prob_not_ixGood_meta par 1 1 2 1 1 (1 / 4) (Pool.P0225.ρStar 1 1 2 1 1 (1 / 4) (1 / 2)) ℓ ωs φ rc0 hL hN one_pos (by norm_num) 5 T
  trivial

/-- **Instantiation of `ix_run`** (copies) on `par` with the concrete ALG and P0225's self-rounding perturbation `ρ⋆` (`ε = 1/2`) (`η = 1`, `L = 1`, `N = 2`, `G = 1`, `γ = 1`,
`wE = 1/4 = par.wE`), horizon `T = 2 ≤ 2^L`, copy `0`. Every hypothesis except the good event is discharged
(`IsLaw`, `N > 0`, `γ > 0`, `wE > 0`, `P.wE = wE`, `T ≤ 2^L`); the result is the pathwise bound for every good prefix
and every `[a, b) ⊆ [0, 2]`. -/
noncomputable example (ℓ : Pool.P0001.LossSeq 2) (ωs : Fin 1 → Bool)
    (φ : ℕ → ℕ → ℕ → Fin (Pool.P0225.withAlgG par 1 1 2 1 1 (1 / 4) (Pool.P0225.ρStar 1 1 2 1 1 (1 / 4) (1 / 2))).K → Fin 1 → Bool)
    (rc0 : RC (Pool.P0225.withAlgG par 1 1 2 1 1 (1 / 4) (Pool.P0225.ρStar 1 1 2 1 1 (1 / 4) (1 / 2))))
    (ω : ℕ → RC (Pool.P0225.withAlgG par 1 1 2 1 1 (1 / 4) (Pool.P0225.ρStar 1 1 2 1 1 (1 / 4) (1 / 2)))) (Lc : ℝ) :=
  ix_run par 1 1 2 1 1 (1 / 4) (Pool.P0225.ρStar 1 1 2 1 1 (1 / 4) (1 / 2)) ℓ ωs φ rc0 Pool.P0207.Tests.par_isLaw (by decide) one_pos
    (by norm_num) (by norm_num) 2 (by norm_num) ω 0 (Lc := Lc)

/-- **Instantiation of `ix_run_meta`** (meta-arm) on the same instance and horizon. -/
noncomputable example (ℓ : Pool.P0001.LossSeq 2) (ωs : Fin 1 → Bool)
    (φ : ℕ → ℕ → ℕ → Fin (Pool.P0225.withAlgG par 1 1 2 1 1 (1 / 4) (Pool.P0225.ρStar 1 1 2 1 1 (1 / 4) (1 / 2))).K → Fin 1 → Bool)
    (rc0 : RC (Pool.P0225.withAlgG par 1 1 2 1 1 (1 / 4) (Pool.P0225.ρStar 1 1 2 1 1 (1 / 4) (1 / 2))))
    (ω : ℕ → RC (Pool.P0225.withAlgG par 1 1 2 1 1 (1 / 4) (Pool.P0225.ρStar 1 1 2 1 1 (1 / 4) (1 / 2)))) (Lc : ℝ) :=
  ix_run_meta par 1 1 2 1 1 (1 / 4) (Pool.P0225.ρStar 1 1 2 1 1 (1 / 4) (1 / 2)) ℓ ωs φ rc0 Pool.P0207.Tests.par_isLaw (by decide) one_pos
    (by norm_num) (by norm_num) 2 (by norm_num) ω (Lc := Lc)

end Pool.P0231.Tests
