import Pool.P0258.Exp2
import Pool.P0228.Tests
import Pool.P0234.Tests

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

/-- **The floor at the rate**: `slot_expect_path2` on `parΛ` with `xf = 1/2`, equal to the instance's only rate, so
the floor hypothesis `hfl` holds with equality (P0255's positive-jump restriction is active at the floor). -/
example (ℓ : LossSeq 2) (φ : ℕ → ℕ → ℕ → Fin parΛ.K → Fin 1 → Bool) (rc₀ : RC parΛ) (T : ℕ) (hT : 1 ≤ T)
    (r : (ℕ → RC parΛ) → Fin 1 → ℕ → ℝ) :=
  Pool.P0258.slot_expect_path2 parΛ ℓ (fun _ => true) φ (by norm_num) (by norm_num) (fun _ _ => by norm_num) rc₀
    Pool.P0228.Tests.isLaw_parΛ (by norm_num) T hT (L := 1) one_pos (by norm_num) layOK_parΛ (fun _ => by norm_num)
    (fun _ => by norm_num) (fun i j _ => le_of_eq (by congr 1)) (by norm_num) (fun _ _ => by norm_num)
    (fun _ _ => 0) 0 0 (fun _ _ => le_rfl) le_rfl le_rfl r (xf := 1 / 2) (fun _ => le_of_eq (by norm_num))

attribute [local instance] Pool.P0082.coinFintype

/-- **`regret_le_absorbedP2` instantiated** (the machine-level statement) on P0234's informative instance `mpK`
(`T = 1`, `L = 1`, rate `1/8`) with the floor `xf = 1/8` equal to the rate and a path-dependent variance budget (the
draw coin's index, as in P0246's test): every hypothesis is discharged jointly. -/
example (ℓ : LossSeq 2) (ω₀ : Pool.P0201.Yc Pool.P0234.Tests.mpK × Pool.P0201.Zc Pool.P0234.Tests.mpK)
    (rc₀ : RC Pool.P0234.Tests.mpK.P) :=
  Pool.P0258.regret_le_absorbedP2 (m := Pool.P0234.Tests.mpK) (T := 1) Pool.P0234.Tests.intended_mpK
    Pool.P0234.Tests.isLaw_parK (by norm_num) ℓ ω₀ rc₀ (by norm_num)
    (by norm_num) (fun _ _ => by norm_num) le_rfl (L := 1) one_pos (by norm_num) Pool.P0234.Tests.layOK_parK
    (fun _ => by norm_num) (fun _ => by norm_num) (fun i j _ => le_of_eq (by congr 1)) (by norm_num)
    (fun _ _ => by norm_num) (by norm_num) (fun _ ω u => (((ω u).2.1 : ℕ) : ℝ)) 0 0
    (fun _ _ _ => Nat.cast_nonneg _) le_rfl le_rfl (fun _ _ _ _ => 0) (xf := 1 / 8) (fun _ => le_of_eq (by norm_num))

end Pool.P0258.Tests
