import Pool.P0210.Split
import Pool.P0194.Tests

/-! # Tests: the regret split applies to P0194's test instance (its round kinds form a law). -/

open Finset Pool.P0001 Pool.P0194

namespace Pool.P0210.Tests

attribute [local instance] Pool.P0050.CoinAlg.fS Pool.P0050.CoinAlg.fY Pool.P0050.CoinAlg.fZ

/-- Non-vacuity: the hypotheses of `regret_split` hold on P0194's test instance. -/
theorem regret_split_instance (ℓ : LossSeq 2) (ωs : Fin 1 → Bool)
    (φ : ℕ → ℕ → ℕ → Fin Pool.P0194.Tests.par.K → Fin 1 → Bool) (rc₀ : RC Pool.P0194.Tests.par) (T : ℕ) (i : Fin 2) :
    ∑ ω : Fin T → RC Pool.P0194.Tests.par, Pool.P0202.pw (wR Pool.P0194.Tests.par) ω *
        ∑ u ∈ range T, ((ℓ u (play Pool.P0194.Tests.par ℓ (extR Pool.P0194.Tests.par rc₀ ω) ωs φ u)).toNat : ℝ) -
      ∑ u ∈ range T, ((ℓ u i).toNat : ℝ) =
      ∑ u ∈ range T, ∑ ω' : Fin u → RC Pool.P0194.Tests.par, Pool.P0202.pw (wR Pool.P0194.Tests.par) ω' *
        (Pool.P0194.Tests.par.wB * (bPol Pool.P0194.Tests.par ℓ (extR Pool.P0194.Tests.par rc₀ ω') u - (ℓ u i).toNat) +
          Pool.P0194.Tests.par.wE *
            (aPol Pool.P0194.Tests.par ℓ ωs φ (extR Pool.P0194.Tests.par rc₀ ω') u - (ℓ u i).toNat) +
          ∑ s : Σ j : Fin Pool.P0194.Tests.par.D, Fin (Pool.P0194.Tests.par.sl j), Pool.P0194.Tests.par.xr s.1 *
            (slotVal Pool.P0194.Tests.par ℓ ωs φ (extR Pool.P0194.Tests.par rc₀ ω') u s - (ℓ u i).toNat)) :=
  regret_split _ ℓ ωs φ Pool.P0194.Tests.par_intended.1 (by norm_num) rc₀ T i

/-- At horizon `0` both sides are `0` (sanity: the empty sum over rounds). -/
theorem expect_loss_zero (ℓ : LossSeq 2) (ωs : Fin 1 → Bool)
    (φ : ℕ → ℕ → ℕ → Fin Pool.P0194.Tests.par.K → Fin 1 → Bool) (rc₀ : RC Pool.P0194.Tests.par) :
    ∑ ω : Fin 0 → RC Pool.P0194.Tests.par, Pool.P0202.pw (wR Pool.P0194.Tests.par) ω *
        ∑ u ∈ range 0, ((ℓ u (play Pool.P0194.Tests.par ℓ (extR Pool.P0194.Tests.par rc₀ ω) ωs φ u)).toNat : ℝ) = 0 := by
  simp

end Pool.P0210.Tests
