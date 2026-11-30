import Pool.P0283.FitAll
import Pool.P0253.Tests

/-! Tests for the joint-fit bridge between the finite twin and the self-rounding ALG. -/

namespace Pool.P0283.Tests

open Pool.P0236 Pool.P0212 Pool.P0194 Pool.P0215.Tests

/-- **`fitAll_twin_iff` instantiates** on P0215's `parL` with the twin (`S = KM = T = 2`), for every coin prefix and
sampling/filter bits. -/
example (ℓ : Pool.P0001.LossSeq 2) (ωs : Fin 1 → Bool)
    (φ : ℕ → ℕ → ℕ → Fin (PG parL 1 (1 / 2) 1 2 1 1 (1 / 4)).K → Fin 1 → Bool)
    (rc₀ : RC (withTwin parL 1 (1 / 2) 1 2 1 1 (1 / 4) 2 2)) (rc : Fin 2 → RC (withTwin parL 1 (1 / 2) 1 2 1 1 (1 / 4) 2 2)) :=
  fitAll_twin_iff parL 1 (1 / 2) 1 2 1 1 (1 / 4) 2 2 ℓ 2 rc₀ ωs φ rc

/-- **`sum_notFitAll_twin_eq` instantiates** on the same instance. -/
example (ℓ : Pool.P0001.LossSeq 2) (ωs : Fin 1 → Bool)
    (φ : ℕ → ℕ → ℕ → Fin (PG parL 1 (1 / 2) 1 2 1 1 (1 / 4)).K → Fin 1 → Bool)
    (rc₀ : RC (withTwin parL 1 (1 / 2) 1 2 1 1 (1 / 4) 2 2)) :=
  sum_notFitAll_twin_eq parL 1 (1 / 2) 1 2 1 1 (1 / 4) 2 2 ℓ 2 rc₀ ωs φ

end Pool.P0283.Tests
