import Pool.P0238.Count
import Pool.P0222.Tests
import Pool.P0223.Tests

/-! Tests for the count bounds. -/

open Finset Pool.P0001 Pool.P0194 Pool.P0203 Pool.P0203.Tests Pool.P0208.Tests

namespace Pool.P0238.Tests

/-- `lenOf` at the coarsest thread is the horizon. -/
theorem lenOf_zero (Θn T : ℕ) (Bt : ℕ → ℕ) : Pool.P0238.lenOf Θn T Bt 0 = T := rfl

/-- `lenOf` at thread `1` with `Θn = 2` and epochs `Bt ≡ 3`: occupancy of threads 1 and 2, `3 + 3 = 6`. -/
theorem lenOf_one : Pool.P0238.lenOf 2 100 (fun _ => 3) 1 = 6 := by decide

/-- The constant `rmax1` bound on an instance: `rmax1 (fun _ => 4) 0 5 ≤ max 1 4 = 4`. -/
theorem rmax1_const_instance : Pool.P0158.rmax1 (fun _ => (4 : ℝ)) 0 5 ≤ 4 := by
  have := Pool.P0238.rmax1_const_le (c := (4 : ℝ)) (by norm_num) 0 5
  simpa using this

/-- **Joint satisfiability of `restD_le`'s parameter hypotheses only** on P0203's `parL` (one copy, one thread, rate
`1/2`; P0222's occupancy parameters; margins `Λ = −1 ≤ Λbar ≡ 0`; slacks `r ≡ 0`). This instance has `Λ < 0`, which
P0228's `slot_expect` excludes; see `restD_le_parΛ` for a consumer-compatible instance. -/
example (ℓ : LossSeq 2) (ω : ℕ → RC parL) (φ : ℕ → ℕ → ℕ → Fin parL.K → Fin 1 → Bool) (T : ℕ) :=
  Pool.P0238.restD_le parL ℓ (fun _ => true) φ (by norm_num) (by norm_num) (fun _ _ => by norm_num) ω T
    layOK_parL (fun _ _ => fits_parL _) (L := 1) (xmin := 1 / 2) (M := 2) (ρ := 1) (nn := 1) (TT := 1) (Θ := 0)
    (by norm_num) (by norm_num) (by norm_num) (fun _ => by show (1 / 2 : ℝ) ≤ 1 / 2; exact le_rfl) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (fun _ => by norm_num) (fun i _ => by norm_num)
    (by simp [Pool.P0191.xrN])
    (fun i hi => by
      have : ¬ i < parL.D := by show ¬ i < 1; omega
      simp [Pool.P0191.xrN, this])
    0 (fun _ => by show (0 : ℕ) ≤ 0; exact le_rfl) (by norm_num) (by norm_num) (fun _ => 0) (fun _ => le_rfl)
    (fun _ _ _ => le_rfl) (fun _ _ => by show (-1 : ℝ) ≤ 0; norm_num) (fun _ => 0) 0 0 le_rfl le_rfl
    (fun _ _ => 0) 0 le_rfl (fun _ _ => le_rfl)

/-! ## Consumer-compatible and two-thread instances -/

/-- P0223's `parΛ` (= `parL` with margin `Λ = 1`) meets the two hypotheses of P0228's `slot_expect` that `parL`
violates or that concern margins: `Λ ≥ 0` and `cB·wB = 1`. -/
theorem parΛ_consumer : (∀ x c, 0 ≤ Pool.P0223.Tests.parΛ.Λ x c) ∧
    Pool.P0223.Tests.parΛ.cB * Pool.P0223.Tests.parΛ.wB = 1 := by
  refine ⟨fun _ _ => by norm_num [Pool.P0223.Tests.parΛ], ?_⟩
  norm_num [Pool.P0223.Tests.parΛ, Pool.P0203.Tests.parL, Pool.P0194.Tests.par]

/-- **`restD_le` on a consumer-compatible instance** (`parΛ`: `Λ = 1 ≤ Λbar ≡ 1`, `Λ ≥ 0`, `cB·wB = 1`), every
parameter hypothesis discharged (joint satisfiability with P0228's `slot_expect`'s parameter hypotheses). -/
example (ℓ : LossSeq 2) (ω : ℕ → RC Pool.P0223.Tests.parΛ)
    (φ : ℕ → ℕ → ℕ → Fin Pool.P0223.Tests.parΛ.K → Fin 1 → Bool) (T : ℕ) :=
  Pool.P0238.restD_le Pool.P0223.Tests.parΛ ℓ (fun _ => true) φ (by norm_num) (by norm_num)
    (fun _ _ => by norm_num) ω T Pool.P0223.Tests.layOK_parΛ (fun _ _ => fits_parL _) (L := 1) (xmin := 1 / 2)
    (M := 2) (ρ := 1) (nn := 1) (TT := 1) (Θ := 0)
    (by norm_num) (by norm_num) (by norm_num) (fun _ => by show (1 / 2 : ℝ) ≤ 1 / 2; exact le_rfl) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (fun _ => by norm_num) (fun i _ => by norm_num)
    (by simp [Pool.P0191.xrN])
    (fun i hi => by
      have : ¬ i < Pool.P0223.Tests.parΛ.D := by show ¬ i < 1; omega
      simp [Pool.P0191.xrN, this])
    0 (fun _ => by show (0 : ℕ) ≤ 0; exact le_rfl) (by norm_num) (by norm_num) (fun _ => 1) (fun _ => zero_le_one)
    (fun _ _ _ => le_rfl) (fun _ _ => by show (1 : ℝ) ≤ 1; exact le_rfl) (fun _ => 0) 0 0 le_rfl le_rfl
    (fun _ _ => 0) 0 le_rfl (fun _ _ => le_rfl)

/-- Every thread fits on P0223's two-thread instance `par2` (one index, one slot per thread). -/
theorem fits_par2 (sp : ℕ → ℕ → Finset (Fin 1)) : Pool.P0176.Fits Pool.P0223.Tests.par2.Lv
    Pool.P0223.Tests.par2.sl sp := by
  intro j
  show (Pool.P0176.blockMem Pool.P0223.Tests.par2.Lv sp j).card ≤ 1
  calc (Pool.P0176.blockMem Pool.P0223.Tests.par2.Lv sp j).card ≤ Fintype.card (Fin 1) := Finset.card_le_univ _
    _ = 1 := Fintype.card_fin 1

/-- **`restD_le` with two threads** (`par2`: `D = 2`, `Bt = (2, 1, 1, …)`, rates `(1/4, 1/8)`, entry thread `1`,
`Λ = 1`): every parameter hypothesis discharged (`xmin = 1/8`, `M = 8`, `ρ = 2`, `Θn = 1`, `Λbar ≡ 1`), Fits for every
run. The per-thread sums of the bound range over two threads. -/
example (ℓ : LossSeq 2) (ω : ℕ → RC Pool.P0223.Tests.par2)
    (φ : ℕ → ℕ → ℕ → Fin Pool.P0223.Tests.par2.K → Fin 1 → Bool) (T : ℕ) :=
  Pool.P0238.restD_le Pool.P0223.Tests.par2 ℓ (fun _ => true) φ (by norm_num) (by norm_num)
    (fun _ _ => by norm_num) ω T Pool.P0223.Tests.layOK_par2 (fun _ _ => fits_par2 _) (L := 1) (xmin := 1 / 8)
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
    (fun _ => zero_le_one) (fun _ _ _ => le_rfl) (fun _ _ => by show (1 : ℝ) ≤ 1; exact le_rfl) (fun _ => 0) 0 0
    le_rfl le_rfl (fun _ _ => 0) 0 le_rfl (fun _ _ => le_rfl)

/-- **Computed lifetime bound on `par2`:** a copy ending in thread `1` lives at most `lenOf 1 T Bt 1 = Bt 0 = 2`
rounds, consistent with P0223's `curT_jump` (the copy is in thread 1 at round 1 and in thread 0 at round 2). -/
theorem lenOf_par2 (T : ℕ) : Pool.P0238.lenOf 1 T Pool.P0223.Tests.par2.Bt 1 = 2 := by
  simp [Pool.P0238.lenOf]

/-- **Parameter negative control on `par2`:** P0171's growth hypothesis `hρ` (`Bt(i−1) ≤ ρ·Bt i`) fails for `ρ = 1`
at `i = 1` (`Bt 0 = 2 > 1 = Bt 1`), so `restD_le` cannot be applied there with `ρ = 1`. -/
theorem hρ_fails_par2 : ¬ ((Pool.P0223.Tests.par2.Bt (1 - 1) : ℝ) ≤ 1 * Pool.P0223.Tests.par2.Bt 1) := by
  norm_num [Pool.P0223.Tests.par2]

end Pool.P0238.Tests
