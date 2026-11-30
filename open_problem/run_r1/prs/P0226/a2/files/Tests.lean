import Pool.P0226.Run
import Pool.P0203.Tests
import Pool.P0207.Tests

/-!
# Tests for P0226 (P0203's instance `parL` = P0194's `par` with `Lv = 2`, with P0212's ALG)
-/

namespace Pool.P0226.Tests

open Pool.P0050 Pool.P0194 Pool.P0212 Pool.P0226 Pool.P0203.Tests

/-- Unit test of the truncation: a sequence vanishing from `2` on sums over `[0, 5)` as over `[0, 2)`. -/
theorem trunc_unit : ∑ u ∈ Finset.Ico 0 5, (if u < 2 then (1 : ℝ) else 0) = ∑ u ∈ Finset.Ico 0 2, (1 : ℝ) := by
  rw [sum_trunc 2 _ (fun u hu => by rw [if_neg (by omega)]) 0 5]
  exact Finset.sum_congr (by norm_num) fun u hu => by simp at hu; rw [if_pos (by omega)]

/-- Negative control for the truncation: after the horizon the truncated losses vanish while the losses do not. -/
theorem trunc_needed : ℓt parL 1 1 2 1 1 (1 / 4) (fun _ _ => 0) (fun _ _ => true) 1 1 0 = 0 ∧
    ℓr (withAlg parL 1 1 2 1 1 (1 / 4) (fun _ _ => 0)) (fun _ _ => true) 1 0 = 1 := by
  refine ⟨by simp [ℓt], by simp [ℓr]⟩

/-- Joint satisfiability of `actHyp_alg`'s non-event hypotheses on `parL` (`η = 1`, `L = 1`, `N = 2`, `G = 1`,
`γ = 1`, `wE = 1/4`, `T = 2`, `xmin = 1/2`). The good events are hypotheses here; their probabilities are bounded by
P0203, P0216, P0220 and P0224. -/
example (ℓ : Pool.P0001.LossSeq 2) (ωs : Fin 1 → Bool)
    (φ : ℕ → ℕ → ℕ → Fin (withAlg parL 1 1 2 1 1 (1 / 4) (fun _ _ => 0)).K → Fin 1 → Bool)
    (rc0 : RC (withAlg parL 1 1 2 1 1 (1 / 4) (fun _ _ => 0)))
    (ω : ℕ → RC (withAlg parL 1 1 2 1 1 (1 / 4) (fun _ _ => 0)))
    (hS : ∀ f, Pool.P0158.GoodV (Pool.P0203.DS (withAlg parL 1 1 2 1 1 (1 / 4) (fun _ _ => 0)) ℓ ωs φ rc0 f)
      (Pool.P0203.gateS (withAlg parL 1 1 2 1 1 (1 / 4) (fun _ _ => 0)) ℓ ωs φ rc0 f)
      (Pool.P0203.rS (withAlg parL 1 1 2 1 1 (1 / 4) (fun _ _ => 0)) f)
      (Pool.P0158.rmax1 (Pool.P0203.rS (withAlg parL 1 1 2 1 1 (1 / 4) (fun _ _ => 0)) f)) 1 2
      (Pool.P0203.pre _ ω 2))
    (hfit : ∀ u, u < 2 → Pool.P0176.Fits (withAlg parL 1 1 2 1 1 (1 / 4) (fun _ _ => 0)).Lv
      (withAlg parL 1 1 2 1 1 (1 / 4) (fun _ _ => 0)).sl (sp (withAlg parL 1 1 2 1 1 (1 / 4) (fun _ _ => 0)) ℓ ω ωs φ u))
    (hB : Pool.P0158.GoodV (Pool.P0216.DB (withAlg parL 1 1 2 1 1 (1 / 4) (fun _ _ => 0)) ℓ rc0) (fun _ _ => true)
      (fun _ => (withAlg parL 1 1 2 1 1 (1 / 4) (fun _ _ => 0)).cB)
      (Pool.P0158.rmax1 (fun _ => (withAlg parL 1 1 2 1 1 (1 / 4) (fun _ _ => 0)).cB)) 1 2 (Pool.P0203.pre _ ω 2))
    (hX : ∀ x, Pool.P0146.IXGood (Pool.P0203.nuD (withAlg parL 1 1 2 1 1 (1 / 4) (fun _ _ => 0)) isLaw_parL
      (by decide)) (Pool.P0220.lossX parL 1 1 2 1 1 (1 / 4) (fun _ _ => 0) ℓ x)
      (Pool.P0220.obsX parL 1 1 2 1 1 (1 / 4) (fun _ _ => 0) ℓ ωs φ rc0 (some x)) (1 / 4 * 1)
      (Pool.P0220.gateX parL 1 1 2 1 1 (1 / 4) (fun _ _ => 0) ℓ ωs φ rc0 x) 1 2 (Pool.P0203.pre _ ω 2))
    (hXm : Pool.P0149.StepGood (Pool.P0149.ixErrV (Pool.P0203.nuD (withAlg parL 1 1 2 1 1 (1 / 4) (fun _ _ => 0))
      isLaw_parL (by decide)) (Pool.P0220.YB parL 1 1 2 1 1 (1 / 4) (fun _ _ => 0) ℓ rc0)
      (Pool.P0220.bPolX parL 1 1 2 1 1 (1 / 4) (fun _ _ => 0) ℓ rc0)
      (Pool.P0220.obsX parL 1 1 2 1 1 (1 / 4) (fun _ _ => 0) ℓ ωs φ rc0 none) (1 / 4 * 1)) (fun _ _ => true)
      (1 / (2 * (1 / 4 * 1))) 2 (Pool.P0203.pre _ ω 2))
    (hA : Pool.P0158.GoodV (Pool.P0224.DA parL 1 1 2 1 1 (1 / 4) (fun _ _ => 0) ℓ ωs φ rc0 isLaw_parL (by decide))
      (fun _ _ => true) (fun _ => (1 + 1 / ((2 : ℕ) * 1)) / (1 / 4)) (fun _ _ => (1 + 1 / ((2 : ℕ) * 1)) / (1 / 4)) 1 2
      (Pool.P0203.pre _ ω 2))
    (hbmax : ∀ u, u < 2 → Pool.P0224.biasR parL 1 1 2 1 1 (1 / 4) (fun _ _ => 0) ℓ ωs φ ω u ≤ 10) : True := by
  have := actHyp_alg parL 1 1 2 1 1 (1 / 4) (fun _ _ => 0) ℓ ω ωs φ 2 rc0 (by norm_num) (by norm_num)
    (fun _ _ => by norm_num) isLaw_parL (by decide) one_pos le_rfl (by simp) one_pos (by norm_num) (by norm_num) le_rfl
    (by norm_num) (show (0 : ℝ) ≤ 4 by norm_num) zero_le_one zero_le_one zero_le_one (xmin := 1 / 2) (by norm_num) (by norm_num)
    (fun _ => show (1 / 2 : ℝ) ≤ 1 / 2 from le_rfl) hS hfit hB hX hXm hA 10 (by norm_num) hbmax
  trivial

end Pool.P0226.Tests
