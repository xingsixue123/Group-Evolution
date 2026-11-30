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

/-- **`sp_PL_twin` instantiates** on the same instance: the forced copy-last runs of the twin and of the
self-rounding ALG have equal start pools, for every copy, coin path, bits and unit. -/
example (ℓ : Pool.P0001.LossSeq 2) (c : Fin 1) (ω : ℕ → RC (PG parL 1 (1 / 2) 1 2 1 1 (1 / 4))) (ωs : Fin 1 → Bool)
    (φ : ℕ → ℕ → ℕ → Fin (PG parL 1 (1 / 2) 1 2 1 1 (1 / 4)).K → Fin 1 → Bool) (t : ℕ) :=
  sp_PL_twin parL 1 (1 / 2) 1 2 1 1 (1 / 4) 2 2 ℓ c ω ωs φ t

open Classical in
/-- **Joint satisfiability of `badTermP_twin_avg1`** on `parL` with the twin (`η = 1`, `ε = 1/2`, `L = 1`, `N = 2`,
`G = γ = 1`, `wE = 1/4`, `S = KM = T = 2`, `Lt = 1`, `κ = 1/2`, `Lp = Lc = 5`, `ps = q = 1/2`), with `B` the averaged
non-fit sum of the self-rounding ALG itself (`hB := le_rfl`): every hypothesis is discharged (P0253's `hS_parL`,
`isLaw_PG`). -/
example (ℓ : Pool.P0001.LossSeq 2) (rc₀ : RC (withTwin parL 1 (1 / 2) 1 2 1 1 (1 / 4) 2 2)) :=
  badTermP_twin_avg1 parL 1 (1 / 2) 1 2 1 1 (1 / 4) 2 2 ℓ hD_parL hLv_parL hlev_parL le_rfl one_pos
    (by norm_num) (by norm_num) zero_le_one Pool.P0253.Tests.hS_parL Pool.P0253.Tests.isLaw_PG
    (show 0 < 2 by norm_num) one_pos (by norm_num [parL, Pool.P0194.Tests.par]) (T := 2) (Lt := 1) (by norm_num)
    le_rfl rc₀ (κ := 1 / 2) (by norm_num) (by norm_num) 5 5 (ps := 1 / 2) (q := 1 / 2) ⟨by norm_num, by norm_num⟩
    (by norm_num) (by norm_num) _ le_rfl

end Pool.P0283.Tests
