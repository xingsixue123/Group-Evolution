import Pool.P0234.Absorb
import Pool.P0223.Tests

/-! Tests for the absorption step on P0223's `parΛ` (one thread with one slot of weight `1/2`, `wE = 1/4`). -/

open Finset Pool.P0001 Pool.P0050 Pool.P0194 Pool.P0223.Tests

namespace Pool.P0234.Tests

theorem isLaw_parΛ : parΛ.IsLaw := Pool.P0203.Tests.isLaw_parL

/-- `absorb_le` instantiates on the instance (`wE = 1/4 > 0`) for every `κ ≥ 0`. -/
theorem absorb_instance (ℓ : LossSeq 2) (φ : ℕ → ℕ → ℕ → Fin parΛ.K → Fin 1 → Bool) (rc₀ : RC parΛ) (T : ℕ)
    (i : Fin 2) (κ : ℝ) (hκ : 0 ≤ κ) :
    Pool.P0234.algTerm parΛ ℓ (fun _ => true) φ rc₀ T i + κ * ∑ u ∈ range T, ∑ ω' : Fin u → RC parΛ,
        Pool.P0202.pw (wR parΛ) ω' * (bPol parΛ ℓ (Pool.P0210.extR parΛ rc₀ ω') u
          - aPol parΛ ℓ (fun _ => true) φ (Pool.P0210.extR parΛ rc₀ ω') u) ≤
      (1 - κ / parΛ.wE) * Pool.P0234.algTerm parΛ ℓ (fun _ => true) φ rc₀ T i +
        κ * regret (Pool.P0055.Sub parΛ.AB.toMachine parΛ.wB isLaw_parΛ.1 (Pool.P0202.wB_le_one parΛ isLaw_parΛ))
          ℓ T :=
  Pool.P0234.absorb_le parΛ ℓ (fun _ => true) φ rc₀ isLaw_parΛ (by norm_num) (by norm_num) T i κ hκ

/-- **Caveat (informative):** the absorbed coefficient `1 − κ/wE` is NEGATIVE on this instance, where
`κ = (Σ_j sl_j)(Σ_j x_j) = 1/2 > wE = 1/4`; the absorbed bound is useful only when `κ ≤ wE`. -/
theorem coef_neg_parΛ :
    1 - ((∑ j : Fin parΛ.D, (parΛ.sl j : ℝ)) * ∑ j : Fin parΛ.D, parΛ.xr j) / parΛ.wE < 0 := by
  norm_num [parΛ, Pool.P0203.Tests.parL, Pool.P0194.Tests.par]

end Pool.P0234.Tests
