import Pool.P0253.Twin
import Pool.P0236.Tests

/-! Tests for the transfer of ALG's interval guarantees to P0236's finite twin. -/

namespace Pool.P0253.Tests

open Pool.P0236 Pool.P0212 Pool.P0194 Pool.P0215.Tests

/-- **`algOK_twin_iff` instantiated** on P0215's `parL` (one copy) with the finite twin at horizon `T = 3` (`L = 2`,
`S = 2`, `KM = 3`, `η = 1`, `ε = 1/8`, `G = γ = 1`, `wE = 1/4`): for every path and every budgets, P0228's `AlgOK`
of the twin and of the self-rounding ALG are equivalent (the fit hypothesis holds since there is one copy). -/
example (ℓ : Pool.P0001.LossSeq 2) (ω : ℕ → RC (PG parL 1 (1 / 8) 2 1 1 1 (1 / 4))) (ωs : Fin 1 → Bool)
    (φ : ℕ → ℕ → ℕ → Fin (PG parL 1 (1 / 8) 2 1 1 1 (1 / 4)).K → Fin 1 → Bool) (v : ℕ → ℝ) (ρ₀ c : ℝ)
    (r : Fin 1 → ℕ → ℝ) :
    Pool.P0228.AlgOK (withTwin parL 1 (1 / 8) 2 1 1 1 (1 / 4) 2 3) ℓ ωs φ 3 v ρ₀ c r ω ↔
      Pool.P0228.AlgOK (PG parL 1 (1 / 8) 2 1 1 1 (1 / 4)) ℓ ωs φ 3 v ρ₀ c r ω :=
  algOK_twin_iff parL 1 (1 / 8) 2 1 1 1 (1 / 4) 2 3 ℓ ωs φ hD_parL hLv_parL hlev_parL one_pos one_pos
    (by norm_num) (by norm_num) zero_le_one 3 (by norm_num) le_rfl ω
    (fun u _ => by
      have := Finset.card_le_univ (active (PG parL 1 (1 / 8) 2 1 1 1 (1 / 4)) ℓ ω ωs φ u)
      simp only [Fintype.card_fin] at this; omega) v ρ₀ c r

/-- **The fit-to-`hfit` bridge on `parL`**: `Σ_j sl_j + 1 ≤ S = 2` holds (one thread, one slot), so every run on which
every thread fits satisfies P0236's `|active| + 1 ≤ S`. -/
theorem hS_parL : (∑ j : Fin parL.D, (parL.sl j : ℝ)) + 1 ≤ (2 : ℕ) := by
  norm_num [parL, Pool.P0194.Tests.par]

/-- **Negative control for `hS`**: with `S = 1` the bridge's hypothesis fails on `parL` (`1 + 1 > 1`). -/
theorem hS_fails_parL : ¬ ((∑ j : Fin parL.D, (parL.sl j : ℝ)) + 1 ≤ (1 : ℕ)) := by
  norm_num [parL, Pool.P0194.Tests.par]

end Pool.P0253.Tests
