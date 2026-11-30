import Pool.P0235.ActOcc
import Pool.P0227.Tests

/-!
# Tests (P0194's instance `par` with P0212's ALG: `η = 1`, `L = 1`, `N = 2`, `G = 1`, `γ = 1`, `wE = 1/4`)
-/

namespace Pool.P0235.Tests

open Pool.P0194 Pool.P0194.Tests Pool.P0212 Pool.P0235

/-- **`htrue_sl` on an actual path of P0227's good event, on an interval running past the horizon** (`T = 2`,
`[0, 5)`, `κ = 1/2`, `Lt = 5`): the truncated sequences make P0186's all-interval form hold. -/
theorem htrue_past_T (ℓ : Pool.P0001.LossSeq 2) (ωs : Fin 1 → Bool)
    (φ : ℕ → ℕ → ℕ → Fin (withAlg par 1 1 2 1 1 (1 / 4) (fun _ _ => 0)).K → Fin 1 → Bool)
    (rc0 : RC (withAlg par 1 1 2 1 1 (1 / 4) (fun _ _ => 0))) :
    ∃ ω : ℕ → RC (withAlg par 1 1 2 1 1 (1 / 4) (fun _ _ => 0)),
      ∑ u ∈ Finset.Ico 0 5, Pool.P0226.aPt par 1 1 2 1 1 (1 / 4) (fun _ _ => 0) ℓ ω ωs φ 2 u ≤
        ∑ u ∈ Finset.Ico 0 5, (AR par 1 1 2 1 1 (1 / 4) (fun _ _ => 0) ℓ ω ωs φ 2 u +
          slT par 1 1 2 1 1 (1 / 4) (fun _ _ => 0) ℓ ω ωs φ 2 rc0 (1 / 2) u) + 5 / (1 / 2) := by
  obtain ⟨ω', hω'⟩ := Pool.P0227.Tests.good_nonempty ℓ ωs φ rc0
  refine ⟨Pool.P0203.extD _ rc0 ω', ?_⟩
  have hpre : Pool.P0203.pre _ (Pool.P0203.extD _ rc0 ω') 2 = ω' := by
    funext i; simp [Pool.P0203.pre, Pool.P0203.extD]; intro h; omega
  exact htrue_sl par 1 1 2 1 1 (1 / 4) (fun _ _ => 0) ℓ (Pool.P0203.extD _ rc0 ω') ωs φ 2 rc0 (by norm_num)
    (by norm_num) (by norm_num) (by rw [hpre]; exact hω') 0 5 (by norm_num)

/-- The slack term vanishes after the horizon (truncation) and is nonnegative. -/
theorem slT_after (ℓ : Pool.P0001.LossSeq 2) (ωs : Fin 1 → Bool)
    (φ : ℕ → ℕ → ℕ → Fin (withAlg par 1 1 2 1 1 (1 / 4) (fun _ _ => 0)).K → Fin 1 → Bool)
    (rc0 : RC (withAlg par 1 1 2 1 1 (1 / 4) (fun _ _ => 0)))
    (ω : ℕ → RC (withAlg par 1 1 2 1 1 (1 / 4) (fun _ _ => 0))) :
    slT par 1 1 2 1 1 (1 / 4) (fun _ _ => 0) ℓ ω ωs φ 2 rc0 (1 / 2) 3 = 0 ∧
      0 ≤ slT par 1 1 2 1 1 (1 / 4) (fun _ _ => 0) ℓ ω ωs φ 2 rc0 (1 / 2) 0 := by
  refine ⟨by unfold slT; simp, slT_nonneg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 0⟩

end Pool.P0235.Tests
