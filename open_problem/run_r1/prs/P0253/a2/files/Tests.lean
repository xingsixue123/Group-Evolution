import Pool.P0253.Twin
import Pool.P0236.Tests
import Pool.P0203.Tests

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

/-- `IsLaw` and `0 < N` for the self-rounding ALG on `parL` (`withAlgG` changes only ALG's fields). -/
theorem isLaw_PG : (PG parL 1 (1 / 2) 1 2 1 1 (1 / 4)).IsLaw := Pool.P0203.Tests.isLaw_parL

/-- **Joint satisfiability of `prob_not_algOK_twin`** on `parL` (`η = 1`, `ε = 1/2`, `L = 1`, `N = 2`, `G = γ = 1`,
`wE = 1/4`, `S = KM = T = 2`), with any budgets: every hypothesis is discharged. -/
example (ℓ : Pool.P0001.LossSeq 2) (ωs : Fin 1 → Bool)
    (φ : ℕ → ℕ → ℕ → Fin (PG parL 1 (1 / 2) 1 2 1 1 (1 / 4)).K → Fin 1 → Bool)
    (rc₀ : RC (withTwin parL 1 (1 / 2) 1 2 1 1 (1 / 4) 2 2))
    (v : (ℕ → RC (withTwin parL 1 (1 / 2) 1 2 1 1 (1 / 4) 2 2)) → ℕ → ℝ) (ρ₀ c : ℝ)
    (r : (ℕ → RC (withTwin parL 1 (1 / 2) 1 2 1 1 (1 / 4) 2 2)) → Fin 1 → ℕ → ℝ) :=
  prob_not_algOK_twin parL 1 (1 / 2) 1 2 1 1 (1 / 4) 2 2 ℓ ωs φ hD_parL hLv_parL hlev_parL one_pos one_pos
    (by norm_num) (by norm_num) zero_le_one hS_parL isLaw_PG 2 (by norm_num) le_rfl rc₀ v ρ₀ c r

/-- **Joint satisfiability of `prob_not_algOK_twin_alg`** on the same instance (P0243's budgets, `κ = 1/2`,
`Lc = 5`): `IsLaw`, `0 < N`, `P.wE = wE`, `T ≤ 2^L`, `T ≤ KM` and `Σ_j sl_j + 1 ≤ S` all hold. -/
example (ℓ : Pool.P0001.LossSeq 2) (ωs : Fin 1 → Bool)
    (φ : ℕ → ℕ → ℕ → Fin (PG parL 1 (1 / 2) 1 2 1 1 (1 / 4)).K → Fin 1 → Bool)
    (rc₀ : RC (withTwin parL 1 (1 / 2) 1 2 1 1 (1 / 4) 2 2)) :=
  prob_not_algOK_twin_alg parL 1 (1 / 2) 1 2 1 1 (1 / 4) 2 2 ℓ ωs φ hD_parL hLv_parL hlev_parL one_pos one_pos
    (by norm_num) (by norm_num) zero_le_one hS_parL isLaw_PG (show 0 < 2 by norm_num) one_pos
    (by norm_num [parL, Pool.P0194.Tests.par]) 2 (by norm_num) le_rfl rc₀ (κ := 1 / 2) (by norm_num) (by norm_num) 5

/-- **Joint satisfiability of `budget_twin`** on the same instance, with `G` = the event that every thread fits
before `T` (the largest event allowed by `hGE`), `[a, b) = [0, 2)`, `κ = 1/2`. -/
example (ℓ : Pool.P0001.LossSeq 2) (ωs : Fin 1 → Bool)
    (φ : ℕ → ℕ → ℕ → Fin (PG parL 1 (1 / 2) 1 2 1 1 (1 / 4)).K → Fin 1 → Bool)
    (rc₀ : RC (withTwin parL 1 (1 / 2) 1 2 1 1 (1 / 4) 2 2)) :=
  budget_twin parL 1 (1 / 2) 1 2 1 1 (1 / 4) 2 2 ℓ ωs φ hD_parL hLv_parL hlev_parL one_pos one_pos
    (by norm_num) (by norm_num) zero_le_one isLaw_PG (show 0 < 2 by norm_num) (by norm_num [parL, Pool.P0194.Tests.par])
    le_rfl (κ := 1 / 2) (by norm_num) 2 (by norm_num) rc₀ (a := 0) (b := 2) (by norm_num) le_rfl
    (fun ω => ∀ t < 2, Pool.P0176.Fits (PG parL 1 (1 / 2) 1 2 1 1 (1 / 4)).Lv (PG parL 1 (1 / 2) 1 2 1 1 (1 / 4)).sl
      (sp (PG parL 1 (1 / 2) 1 2 1 1 (1 / 4)) ℓ (Pool.P0210.extR (PG parL 1 (1 / 2) 1 2 1 1 (1 / 4)) rc₀ ω) ωs φ t))
    (fun _ h => h)

/-- **`hfit_of_fits` instantiated** on `parL` with `S = 2`: fitting threads give `|active| + 1 ≤ 2`. -/
example (ℓ : Pool.P0001.LossSeq 2) (ωs : Fin 1 → Bool)
    (φ : ℕ → ℕ → ℕ → Fin (PG parL 1 (1 / 2) 1 2 1 1 (1 / 4)).K → Fin 1 → Bool)
    (ω : ℕ → RC (PG parL 1 (1 / 2) 1 2 1 1 (1 / 4))) (T : ℕ)
    (hfit : ∀ t < T, Pool.P0176.Fits (PG parL 1 (1 / 2) 1 2 1 1 (1 / 4)).Lv (PG parL 1 (1 / 2) 1 2 1 1 (1 / 4)).sl
      (sp (PG parL 1 (1 / 2) 1 2 1 1 (1 / 4)) ℓ ω ωs φ t)) :
    ∀ u < T, (active (PG parL 1 (1 / 2) 1 2 1 1 (1 / 4)) ℓ ω ωs φ u).card + 1 ≤ 2 :=
  hfit_of_fits parL 1 (1 / 2) 1 2 1 1 (1 / 4) 2 ℓ ωs φ hS_parL ω T hfit

end Pool.P0253.Tests
