import Pool.P0265.Bud
import Pool.P0228.Tests
import Pool.P0225.Rho

/-! Tests for the budget bound of P0250's variance term. -/

namespace Pool.P0265.Tests

open Finset Pool.P0194 Pool.P0212 Pool.P0210 Pool.P0223.Tests

local notation "RS" => Pool.P0225.ρStar 1 1 2 1 1 (1 / 4) (1 / 2)

local notation "QΛ" => Pool.P0225.withAlgG parΛ 1 1 2 1 1 (1 / 4) RS

/-- **`budget_goodAll` instantiates** on P0223's `parΛ` with the `ρ⋆` ALG at `T = 2`, `κ = 1/2` (every hypothesis
discharged): P0250's variance term is `≤ 2·Cb(1)`. -/
example (ℓ : Pool.P0001.LossSeq 2) (φ : ℕ → ℕ → ℕ → Fin (QΛ).K → Fin 1 → Bool) (rc0 : RC (QΛ))
    (cstar : ℕ → ℕ → Fin 1) :=
  budget_goodAll parΛ 1 1 2 1 1 (1 / 4) RS ℓ (fun _ => true) φ 2 rc0 Pool.P0228.Tests.isLaw_parΛ (by decide)
    zero_le_one (by norm_num) (by norm_num) one_pos le_rfl (κ := 1 / 2) (by norm_num) (by norm_num) 5 5 5 5 cstar

/-- **The budget constant at these parameters** (one slot): `Cb(1) = 2·((1/2)·(1 + 1/8)·4 + (1 + 1 + (1/2)·(4 + 1/2)))
+ 1/4 = 13.25`, so the variance term costs `≤ 26.5` at `T = 2` here; `Cb` is small only at small `η`, `γ`, `κ` and
large `N`, `G` (P0243's `Cb_small`). -/
theorem Cb_value : Pool.P0243.Cb 1 2 1 1 (1 / 4) 1 (1 / 2) = 53 / 4 := by
  unfold Pool.P0243.Cb; norm_num

end Pool.P0265.Tests
