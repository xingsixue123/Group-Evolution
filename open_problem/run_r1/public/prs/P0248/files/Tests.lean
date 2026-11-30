import Pool.P0248.Alg
import Pool.P0238.Tests
import Pool.P0233.Tests

/-! Tests for the window-slack split. -/

open Finset Pool.P0001 Pool.P0194 Pool.P0212 Pool.P0210

namespace Pool.P0248.Tests

/-- **`sum_Wj_le` on P0223's two-thread instance `par2`** (every thread fits on every run, P0238's `fits_par2`),
with budget `v ≡ 1` and `R0 = 1`: all hypotheses discharged. -/
example (ℓ : LossSeq 2) (ω : ℕ → RC Pool.P0223.Tests.par2)
    (φ : ℕ → ℕ → ℕ → Fin Pool.P0223.Tests.par2.K → Fin 1 → Bool) (T : ℕ) (j : Fin Pool.P0223.Tests.par2.D) :=
  Pool.P0248.sum_Wj_le Pool.P0223.Tests.par2 ℓ (fun _ => true) φ (by norm_num) (by norm_num)
    (fun _ _ => by norm_num) ω T Pool.P0223.Tests.layOK_par2 (fun _ _ => Pool.P0238.Tests.fits_par2 _) j
    (fun _ => 1) (fun _ => zero_le_one) 1 zero_le_one

/-- **`restD_split` on `par2`** (`v ≡ 1`, `R0 = 1`, `ρ₀ = c = 0`): all hypotheses discharged. -/
example (ℓ : LossSeq 2) (ω : ℕ → RC Pool.P0223.Tests.par2)
    (φ : ℕ → ℕ → ℕ → Fin Pool.P0223.Tests.par2.K → Fin 1 → Bool) (T : ℕ) :=
  Pool.P0248.restD_split Pool.P0223.Tests.par2 ℓ (fun _ => true) φ (by norm_num) (by norm_num)
    (fun _ _ => by norm_num) ω T Pool.P0223.Tests.layOK_par2 (fun _ _ => Pool.P0238.Tests.fits_par2 _)
    (fun j => by fin_cases j <;> norm_num [Pool.P0223.Tests.par2]) 1 (fun _ => 1) (fun _ => zero_le_one) 0 0 1
    zero_le_one

/-- **`restD_eq_v` computed on `par2`:** with `v ≡ 1` and horizon `3`, `restD` exceeds its `v = 0` value by exactly
`(Σ_j x_j)·(Σ_j sl_j)·3 = (1/4 + 1/8)·2·3 = 9/4`. -/
theorem restD_v_par2 (ℓ : LossSeq 2) (ω : ℕ → RC Pool.P0223.Tests.par2)
    (φ : ℕ → ℕ → ℕ → Fin Pool.P0223.Tests.par2.K → Fin 1 → Bool) (r : Fin 1 → ℕ → ℝ) :
    Pool.P0228.restD Pool.P0223.Tests.par2 ℓ (fun _ => true) φ (by norm_num) (by norm_num) (fun _ _ => by norm_num)
        3 1 (fun _ => 1) 0 0 r ω =
      Pool.P0228.restD Pool.P0223.Tests.par2 ℓ (fun _ => true) φ (by norm_num) (by norm_num)
        (fun _ _ => by norm_num) 3 1 (fun _ => 0) 0 0 r ω + 9 / 4 := by
  rw [Pool.P0248.restD_eq_v]
  congr 1
  simp [Pool.P0154.isum, Pool.P0223.Tests.par2, Fin.sum_univ_two]
  norm_num

/-- **Negative control: the window budget is charged.** One jump pair whose window `[0, 2)` carries budget `v ≡ 1`
costs `max 0 (R0 + V[0,2)) = 2` at `R0 = 0`, so the per-pair term is not bounded by `R0` alone; this is the part
`sum_Wj_le` bounds by multiplicity (`S'·V[0,T)`) rather than by `|Wj|·V[0,T)`. -/
theorem window_charged : max 0 ((0 : ℝ) + Pool.P0154.isum (fun _ => 1) 0 2) = 2 := by
  simp [Pool.P0154.isum]

local notation "QΛ" => withAlg Pool.P0223.Tests.parΛ 1 1 2 1 1 (1 / 4) (fun _ _ => 0)

/-- **`good_alg` on P0233's consumer instance** (`parΛ` with P0212's ALG, `T = 2`, `Ls = 1`, `κ = 1/2`, `Lc = 5`,
`δ = 0`): all hypotheses discharged. -/
example (ℓ : LossSeq 2) (φ : ℕ → ℕ → ℕ → Fin (QΛ).K → Fin 1 → Bool) (rc0 : RC (QΛ)) :=
  Pool.P0248.good_alg Pool.P0223.Tests.parΛ 1 1 2 1 1 (1 / 4) (fun _ _ => 0) ℓ (fun _ => true) φ rc0
    (by unfold withAlg; norm_num) (by unfold withAlg; norm_num) (fun _ _ => by unfold withAlg; norm_num)
    Pool.P0228.Tests.isLaw_parΛ 2 (Ls := 1) Pool.P0223.Tests.layOK_parΛ (fun _ => by unfold withAlg; norm_num)
    one_pos le_rfl one_pos (by norm_num) (κ := 1 / 2) (by norm_num) (Lc := 5) (by norm_num)

end Pool.P0248.Tests
