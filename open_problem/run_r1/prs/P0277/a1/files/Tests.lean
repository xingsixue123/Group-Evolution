import Pool.P0277.Bad
import Pool.P0253.Tests

/-! Tests for the bad-event term of the finite-twin machine. -/

namespace Pool.P0277.Tests

open Pool.P0236 Pool.P0212 Pool.P0194 Pool.P0215.Tests

/-- **`badTermP_twin_le` instantiates** on P0215's `parL` with the finite twin (`η = 1`, `ε = 1/2`, `L = 1`, `N = 2`,
`G = γ = 1`, `wE = 1/4`, `S = KM = T = 2`, `κ = 1/2`, `Ls = Lc = 5`): every hypothesis is discharged (joint
satisfiability). -/
example (ℓ : Pool.P0001.LossSeq 2) (ωs : Fin 1 → Bool)
    (φ : ℕ → ℕ → ℕ → Fin (PG parL 1 (1 / 2) 1 2 1 1 (1 / 4)).K → Fin 1 → Bool)
    (rc₀ : RC (withTwin parL 1 (1 / 2) 1 2 1 1 (1 / 4) 2 2)) :=
  badTermP_twin_le parL 1 (1 / 2) 1 2 1 1 (1 / 4) 2 2 ℓ ωs φ hD_parL hLv_parL hlev_parL one_pos one_pos
    (by norm_num) (by norm_num) zero_le_one Pool.P0253.Tests.hS_parL Pool.P0253.Tests.isLaw_PG
    (show 0 < 2 by norm_num) one_pos (by norm_num [parL, Pool.P0194.Tests.par]) 2 (by norm_num) le_rfl rc₀
    (κ := 1 / 2) (by norm_num) (by norm_num) 5 5

/-- **`notFits_twin_eq`**: the twin's and the self-rounding ALG's fit-failure weights coincide on `parL`. -/
example (ℓ : Pool.P0001.LossSeq 2) (ωs : Fin 1 → Bool)
    (φ : ℕ → ℕ → ℕ → Fin (PG parL 1 (1 / 2) 1 2 1 1 (1 / 4)).K → Fin 1 → Bool)
    (rc₀ : RC (withTwin parL 1 (1 / 2) 1 2 1 1 (1 / 4) 2 2)) :=
  notFits_twin_eq parL 1 (1 / 2) 1 2 1 1 (1 / 4) 2 2 ℓ ωs φ 2 rc₀

end Pool.P0277.Tests
