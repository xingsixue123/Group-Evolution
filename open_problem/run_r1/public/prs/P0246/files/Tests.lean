import Pool.P0246.AbsorbP
import Pool.P0234.Tests

/-! Tests for the path-dependent absorbed regret bound. -/

open Finset Pool.P0001 Pool.P0050 Pool.P0194 Pool.P0201 Pool.P0234.Tests

namespace Pool.P0246.Tests

attribute [local instance] Pool.P0082.coinFintype

/-- **Generalization check:** with path-independent budgets, the good/bad terms are P0234's (definitionally). -/
theorem goodTermP_const {n : ℕ} {ι : Type} [LinearOrder ι] [Fintype ι] (P : ParD n ι) (ℓ : LossSeq n)
    (ωs : ι → Bool) (φ : ℕ → ℕ → ℕ → Fin P.K → ι → Bool) (hD : 0 < P.D) (hLv : 0 < P.Lv)
    (hlev : ∀ r a, P.lev r a + 1 < P.Lv) (rc₀ : RC P) (T : ℕ) (L : ℝ) (v : ℕ → ℝ) (ρ₀ c : ℝ) (r : ι → ℕ → ℝ) :
    goodTermP P ℓ ωs φ hD hLv hlev rc₀ T L (fun _ => v) ρ₀ c (fun _ => r) =
      Pool.P0234.goodTerm P ℓ ωs φ hD hLv hlev rc₀ T L v ρ₀ c r := rfl

theorem badTermP_const {n : ℕ} {ι : Type} [LinearOrder ι] [Fintype ι] (P : ParD n ι) (ℓ : LossSeq n)
    (ωs : ι → Bool) (φ : ℕ → ℕ → ℕ → Fin P.K → ι → Bool) (rc₀ : RC P) (T : ℕ) (L : ℝ) (v : ℕ → ℝ) (ρ₀ c : ℝ)
    (r : ι → ℕ → ℝ) :
    badTermP P ℓ ωs φ rc₀ T L (fun _ => v) ρ₀ c (fun _ => r) = Pool.P0234.badTerm P ℓ ωs φ rc₀ T L v ρ₀ c r := rfl

/-- **Joint satisfiability with a genuinely path-dependent budget** on P0234's informative instance `mpK` (`T = 1`,
`L = 1`): `v` reads the draw coin of the path (`v arr ω u = index of ω u's draw coin`, nonnegative), `ρ₀ = c = 0`,
zero copy budgets. Every hypothesis is discharged. -/
example (ℓ : LossSeq 2) (ω₀ : Yc mpK × Zc mpK) (rc₀ : RC mpK.P) :=
  regret_le_absorbedP (m := mpK) (T := 1) intended_mpK isLaw_parK (by norm_num) ℓ ω₀ rc₀ (by norm_num)
    (by norm_num) (fun _ _ => by norm_num) le_rfl (L := 1) one_pos (by norm_num) layOK_parK (fun _ => by norm_num)
    (fun _ => by norm_num) (fun i j _ => le_of_eq (by congr 1)) (by norm_num) (fun _ _ => by norm_num)
    (by norm_num) (fun _ ω u => (((ω u).2.1 : ℕ) : ℝ)) 0 0 (fun _ _ _ => Nat.cast_nonneg _) le_rfl le_rfl
    (fun _ _ _ _ => 0)

end Pool.P0246.Tests
