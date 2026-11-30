import Pool.P0247.Win
import Pool.P0238.Tests

/-! Tests for the window-budget count bound. -/

open Finset Pool.P0001 Pool.P0194 Pool.P0203 Pool.P0203.Tests Pool.P0208.Tests

namespace Pool.P0247.Tests

/-- Every thread fits on P0223's two-thread instance `par2` (one index, one slot per thread). -/
theorem fits_par2' (sp : ℕ → ℕ → Finset (Fin 1)) : Pool.P0176.Fits Pool.P0223.Tests.par2.Lv
    Pool.P0223.Tests.par2.sl sp := by
  intro j
  show (Pool.P0176.blockMem Pool.P0223.Tests.par2.Lv sp j).card ≤ 1
  calc (Pool.P0176.blockMem Pool.P0223.Tests.par2.Lv sp j).card ≤ Fintype.card (Fin 1) := Finset.card_le_univ _
    _ = 1 := Fintype.card_fin 1

/-- **`restD_le_win` with two threads** (budget `v ≡ 1`, `ρ₁ = 0`) (`par2`: `D = 2`, `Bt = (2, 1, 1, …)`, rates `(1/4, 1/8)`, entry thread `1`,
`Λ = 1`): every parameter hypothesis discharged (`xmin = 1/8`, `M = 8`, `ρ = 2`, `Θn = 1`, `Λbar ≡ 1`), Fits for every
run. The per-thread sums of the bound range over two threads. -/
example (ℓ : LossSeq 2) (ω : ℕ → RC Pool.P0223.Tests.par2)
    (φ : ℕ → ℕ → ℕ → Fin Pool.P0223.Tests.par2.K → Fin 1 → Bool) (T : ℕ) :=
  Pool.P0247.restD_le_win Pool.P0223.Tests.par2 ℓ (fun _ => true) φ (by norm_num) (by norm_num)
    (fun _ _ => by norm_num) ω T Pool.P0223.Tests.layOK_par2 (fun _ _ => fits_par2' _) (L := 1) (xmin := 1 / 8)
    (M := 8) (ρ := 2) (nn := 1) (TT := 1) (Θ := 1)
    (by norm_num) (by norm_num) (by norm_num)
    (fun j => by fin_cases j <;> norm_num [Pool.P0223.Tests.par2]) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
    (fun i => by show 0 < (if i = 0 then 2 else 1 : ℕ); split_ifs <;> norm_num)
    (fun i hi => by
      show ((if i - 1 = 0 then 2 else 1 : ℕ) : ℝ) ≤ 2 * ((if i = 0 then 2 else 1 : ℕ) : ℝ)
      split_ifs <;> first | norm_num | (exfalso; omega))
    (by norm_num [Pool.P0191.xrN, Pool.P0223.Tests.par2])
    (fun i hi => by
      rcases Nat.lt_or_ge i 2 with h | h
      · have hi1 : i = 1 := by omega
        subst hi1
        norm_num [Pool.P0191.xrN, Pool.P0223.Tests.par2]
      · have : ¬ i < Pool.P0223.Tests.par2.D := by show ¬ i < 2; omega
        simp only [Pool.P0191.xrN, this, dite_false]
        exact le_trans (by norm_num) (le_max_left _ _))
    1 (fun _ => by show (1 : ℕ) ≤ 1; exact le_rfl) (by norm_num) (by norm_num) (fun _ => 1)
    (fun _ => zero_le_one) (fun _ _ _ => le_rfl) (fun _ _ => by show (1 : ℝ) ≤ 1; exact le_rfl) (fun _ => 1) (fun _ => zero_le_one) 0 0
    le_rfl le_rfl 0 le_rfl

/-- **`good_restD_win` with a path-dependent budget** on P0223's `par2`: `v ω u` = the index of round `u`'s draw coin
(nonnegative), `ρ₀ = c = ρ₁ = 0`, `G` = every thread fits (true for every run). Every hypothesis discharged (joint
satisfiability only). -/
example (ℓ : LossSeq 2) (φ : ℕ → ℕ → ℕ → Fin Pool.P0223.Tests.par2.K → Fin 1 → Bool) (rc₀ : RC Pool.P0223.Tests.par2)
    (T : ℕ) (hL : Pool.P0223.Tests.par2.IsLaw) (hN : 0 < Pool.P0223.Tests.par2.N) :=
  Pool.P0247.good_restD_win Pool.P0223.Tests.par2 ℓ (fun _ => true) φ (by norm_num) (by norm_num)
    (fun _ _ => by norm_num) hL hN rc₀ T Pool.P0223.Tests.layOK_par2 (L := 1) (xmin := 1 / 8)
    (M := 8) (ρ := 2) (nn := 1) (TT := 1) (Θ := 1)
    (by norm_num) (by norm_num) (by norm_num)
    (fun j => by fin_cases j <;> norm_num [Pool.P0223.Tests.par2]) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
    (fun i => by show 0 < (if i = 0 then 2 else 1 : ℕ); split_ifs <;> norm_num)
    (fun i hi => by
      show ((if i - 1 = 0 then 2 else 1 : ℕ) : ℝ) ≤ 2 * ((if i = 0 then 2 else 1 : ℕ) : ℝ)
      split_ifs <;> first | norm_num | (exfalso; omega))
    (by norm_num [Pool.P0191.xrN, Pool.P0223.Tests.par2])
    (fun i hi => by
      rcases Nat.lt_or_ge i 2 with h | h
      · have hi1 : i = 1 := by omega
        subst hi1
        norm_num [Pool.P0191.xrN, Pool.P0223.Tests.par2]
      · have : ¬ i < Pool.P0223.Tests.par2.D := by show ¬ i < 2; omega
        simp only [Pool.P0191.xrN, this, dite_false]
        exact le_trans (by norm_num) (le_max_left _ _))
    1 (fun _ => by show (1 : ℕ) ≤ 1; exact le_rfl) (by norm_num) (by norm_num) (fun _ => 1)
    (fun _ => zero_le_one) (fun _ _ _ => le_rfl) (fun _ _ => by show (1 : ℝ) ≤ 1; exact le_rfl)
    (fun ω u => (((ω u).2.1 : ℕ) : ℝ)) (fun _ _ => Nat.cast_nonneg _) 0 0 le_rfl le_rfl 0 le_rfl
    (fun ω => ∀ t < T, Pool.P0176.Fits Pool.P0223.Tests.par2.Lv Pool.P0223.Tests.par2.sl
      (sp Pool.P0223.Tests.par2 ℓ (Pool.P0210.extR _ rc₀ ω) (fun _ => true) φ t)) (fun _ h => h)

end Pool.P0247.Tests
