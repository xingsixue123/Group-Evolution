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

/-- **The window form improves on P0238's constant budget** (per thread, as functions of the counts): P0238 with
`Rb = ρ₁ + V[0,T)` charges `S'·C_j·(ρ₁ + V)` for the copy budgets; `restD_le_win` charges `S'·C_j·ρ₁ + S'·V`. With
`S' > 0`, `V > 0` and `C_j ≥ 2` the new term is strictly smaller (here `S' = 2`, `C_j = 3`, `ρ₁ = 1`, `V = 5`: `16 < 36`). -/
theorem window_term_lt : (2 : ℝ) * 3 * 1 + 2 * 5 < 2 * 3 * (1 + 5) := by norm_num

/-- In general: for `S' > 0`, `V > 0`, `C ≥ 2`, `ρ₁ ≥ 0`, the window budget term is strictly below P0238's. -/
theorem window_term_lt_gen {S' C ρ₁ V : ℝ} (hS : 0 < S') (hV : 0 < V) (hC : 2 ≤ C) :
    S' * C * ρ₁ + S' * V < S' * C * (ρ₁ + V) := by
  have h1 : 0 < S' * V := mul_pos hS hV
  have h2 : S' * V * 1 ≤ S' * V * (C - 1) := mul_le_mul_of_nonneg_left (by linarith) h1.le
  have e : S' * C * (ρ₁ + V) = S' * C * ρ₁ + S' * V * (C - 1) + S' * V := by ring
  rw [e]; linarith

/-- **Negative control for the multiplicity bound** (the role of P0223's `mult_le`, i.e. of `Fits`/`LayOK`): three
overlapping windows `[0, 2)` with `v ≡ 1` have total budget `6`, more than `S'·V[0,2) = 2` for `S' = 1`. So the
window form gives `S'·V` only when the windows overlap at most `S'` times. -/
theorem overlap_control :
    (1 : ℝ) * Pool.P0154.isum (fun _ => (1 : ℝ)) 0 2 <
      ∑ _i : Fin 3, Pool.P0154.isum (fun _ => (1 : ℝ)) 0 2 := by
  simp [Pool.P0154.isum]

end Pool.P0247.Tests
