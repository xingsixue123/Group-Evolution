import Pool.P0258.Exp2
import Pool.P0228.Tests

/-! Tests for the expectation step with `restD2` (P0228's test instance `parΛ`). -/

open Finset Pool.P0001 Pool.P0050 Pool.P0194 Pool.P0203 Pool.P0223.Tests

namespace Pool.P0258.Tests

/-- **Joint satisfiability** of `slot_expect_path2` on `parΛ` (one copy, one thread, rate `1/2`): every parameter
hypothesis discharged, with the zero path budget, the floor `xf = 0` and any copy budget; at `L = 1` the failure terms
are `≥ 1`, so this instance only shows joint satisfiability (P0228's informative choice `L = 2 log(T+1) + 5` applies
verbatim). -/
example (ℓ : LossSeq 2) (φ : ℕ → ℕ → ℕ → Fin parΛ.K → Fin 1 → Bool) (rc₀ : RC parΛ) (T : ℕ) (hT : 1 ≤ T)
    (r : (ℕ → RC parΛ) → Fin 1 → ℕ → ℝ) :=
  Pool.P0258.slot_expect_path2 parΛ ℓ (fun _ => true) φ (by norm_num) (by norm_num) (fun _ _ => by norm_num) rc₀
    Pool.P0228.Tests.isLaw_parΛ (by norm_num) T hT (L := 1) one_pos (by norm_num) layOK_parΛ (fun _ => by norm_num)
    (fun _ => by norm_num) (fun i j _ => le_of_eq (by congr 1)) (by norm_num) (fun _ _ => by norm_num)
    (fun _ _ => 0) 0 0 (fun _ _ => le_rfl) le_rfl le_rfl r (xf := 0) (fun _ => by norm_num)

/-- `goodTermP2 ≤ goodTermP` instantiated on `parΛ`. -/
example (ℓ : LossSeq 2) (φ : ℕ → ℕ → ℕ → Fin parΛ.K → Fin 1 → Bool) (rc₀ : RC parΛ) (T : ℕ)
    (r : (ℕ → RC parΛ) → Fin 1 → ℕ → ℝ) :=
  Pool.P0258.goodTermP2_le parΛ ℓ (fun _ => true) φ (by norm_num) (by norm_num) (fun _ _ => by norm_num) rc₀ T 1
    (fun _ _ => 0) 0 0 r 0 Pool.P0228.Tests.isLaw_parΛ (fun _ _ => by norm_num) le_rfl le_rfl

end Pool.P0258.Tests
