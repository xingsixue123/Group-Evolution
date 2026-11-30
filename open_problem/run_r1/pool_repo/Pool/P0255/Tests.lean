import Pool.P0255.Probe2
import Pool.P0223.Tests

namespace Pool.P0255.Tests

open Finset Pool.P0001 Pool.P0194 Pool.P0223.Tests Pool.P0255

/-- P0223's test instance with a large margin at round `1` only. -/
noncomputable abbrev parBig1 : ParD 2 (Fin 1) := { parΛ with Λ := fun _ c => if c = 1 then 100 else 0 }

/-- **The check-round maximum excludes the last round.** For the copy entering at round `0` with window end `2`, the
check rounds are `[0, 1)`: `ΛMc = 0`, while P0223's all-round `ΛM` (over `[0, 2)`) is `100`. -/
theorem ΛMc_excludes_last : ΛMc parBig1 2 0 = 0 ∧ Pool.P0223.ΛM parBig1 2 0 = 100 := by
  have hE : parBig1.E 0 = 0 := rfl
  constructor
  · unfold ΛMc
    rw [hE, dif_pos ⟨0, by simp⟩]
    simp
  · unfold Pool.P0223.ΛM
    rw [hE, dif_pos ⟨0, by simp⟩]
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun c hc => ?_
      simp only [parBig1]; split_ifs <;> norm_num
    · have h1 : (1 : ℕ) ∈ Finset.Ico 0 2 := by simp
      have := Finset.le_sup' (fun c => parBig1.Λ 0 c) h1
      simpa [parBig1] using this

/-- **Positive jumps only**: into a thread at the floor there is no jump to pay for (`WjP = ∅`). -/
theorem WjP_floor {n : ℕ} {ι : Type} [LinearOrder ι] [Fintype ι] (P : ParD n ι) (ℓ : LossSeq n) (ωs : ι → Bool)
    (φ : ℕ → ℕ → ℕ → Fin P.K → ι → Bool) (hD : 0 < P.D) (hLv : 0 < P.Lv) (hlev : ∀ r a, P.lev r a + 1 < P.Lv)
    (ω : ℕ → RC P) (T : ℕ) (xf : ℝ) (j : Fin P.D) (hj : P.xr j ≤ xf) :
    Pool.P0255.WjP P ℓ ωs φ hD hLv hlev ω T xf j = ∅ := by
  unfold Pool.P0255.WjP; rw [if_pos hj]

/-! ## Instantiations of the headline statements -/

/-- **`probe_le_restD2` instantiates on P0223's `parΛ`** (one thread, rate `1/2`) with the floor at the rate
(`xf = x₀`, so `hfl` holds with equality): every parameter hypothesis is discharged; only the run-dependent ones
(fits, good events, ALG's interval guarantees) remain as binders. -/
example (ℓ : LossSeq 2) (φ : ℕ → ℕ → ℕ → Fin parΛ.K → Fin 1 → Bool) (rc0 : RC parΛ)
    (ω : ℕ → RC parΛ) (T : ℕ) (hT : 1 ≤ T) {L : ℝ} (hL : 0 < L)
    (hfit : ∀ t < T, Pool.P0176.Fits parΛ.Lv parΛ.sl (sp parΛ ℓ ω (fun _ => true) φ t))
    (hgS : ∀ x, Pool.P0158.GoodV (Pool.P0203.DS parΛ ℓ (fun _ => true) φ rc0 x)
      (Pool.P0203.gateS parΛ ℓ (fun _ => true) φ rc0 x)
      (Pool.P0203.rS parΛ x) (Pool.P0158.rmax1 (Pool.P0203.rS parΛ x)) L T (Pool.P0203.pre parΛ ω T))
    (hgB : Pool.P0158.GoodV (Pool.P0216.DB parΛ ℓ rc0) (fun _ _ => true) (fun _ => parΛ.cB)
      (Pool.P0158.rmax1 (fun _ => parΛ.cB)) L T (Pool.P0203.pre parΛ ω T))
    (r : Fin 1 → ℕ → ℝ)
    (hint : ∀ a b, a ≤ b → b ≤ T →
      -Pool.P0154.isum (fun u => bPol parΛ ℓ ω u - aPol parΛ ℓ (fun _ => true) φ ω u) a b ≤
        0 + Pool.P0154.isum (fun _ => (0 : ℝ)) a b + 0 * Real.sqrt ((b : ℝ) - a))
    (hA : ∀ x t, t ≤ T → parΛ.E x < t → (∀ u, parΛ.E x ≤ u → u < t → x ∈ active parΛ ℓ ω (fun _ => true) φ u) →
      Pool.P0154.isum (fun u => aPol parΛ ℓ (fun _ => true) φ ω u) (parΛ.E x) t ≤
        Pool.P0154.isum (fun u => ℓr parΛ ℓ u x) (parΛ.E x) t + r x t) :=
  probe_le_restD2 parΛ ℓ (fun _ => true) φ (by norm_num) (by norm_num) (fun _ _ => by norm_num) rc0 ω T hT hL
    (by norm_num) layOK_parΛ (fun _ => by norm_num) (fun i j _ => le_of_eq (by congr 1)) (by norm_num)
    (fun _ _ => by norm_num) hfit hgS hgB (fun _ => 0) 0 0 (fun _ => le_rfl) le_rfl le_rfl (xf := parΛ.xr 0)
    (fun j => by rw [Subsingleton.elim j 0]) hint r hA

/-- **`restD2_le` instantiates on `parΛ`** with every parameter hypothesis discharged (`xmin = 1/2`, `M = 2`, `ρ = 1`,
`Θ = 0`, `Λbar ≡ 1`, floor `xf = 1/2`); only the fits remain. -/
example (ℓ : LossSeq 2) (φ : ℕ → ℕ → ℕ → Fin parΛ.K → Fin 1 → Bool) (ω : ℕ → RC parΛ) (T : ℕ) {L : ℝ} (hL : 0 ≤ L)
    (hfit : ∀ t < T, Pool.P0176.Fits parΛ.Lv parΛ.sl (sp parΛ ℓ ω (fun _ => true) φ t)) :=
  restD2_le parΛ ℓ (fun _ => true) φ (by norm_num) (by norm_num) (fun _ _ => by norm_num) ω T layOK_parΛ hfit
    (xmin := 1 / 2) (M := 2) (ρ := 1) (nn := 1) (TT := 0) (Θ := 0) hL (by norm_num) (by norm_num)
    (fun _ => le_rfl) (by norm_num) le_rfl (by norm_num) zero_le_one (fun _ => by norm_num)
    (fun i _ => by norm_num) (by simp [Pool.P0191.xrN])
    (fun i hi => by
      unfold Pool.P0191.xrN
      rw [dif_neg (by simp; omega)]
      norm_num)
    0 (fun _ => le_rfl) (by norm_num) (by norm_num) (fun _ => 1) (fun _ => zero_le_one) (fun _ _ _ => le_rfl)
    (fun _ _ _ => le_rfl) (fun _ => 0) (fun _ => le_rfl) 0 0 le_rfl le_rfl 0 le_rfl (1 / 2) (by norm_num)

/-! ### Two threads, floor strictly between the rates (P0223's `par2`: `x₀ = 1/4 > xf = 1/8 = x₁`) -/

/-- The floor `xf = 1/8` is below every rate of `par2`. -/
theorem hfl_par2 : ∀ j, (1 / 8 : ℝ) ≤ par2.xr j := by
  intro j; fin_cases j <;> norm_num [par2]

/-- **The floor refinement is exercised**: with `xf = 1/8`, thread `1` (rate `1/8`) is at the floor, so its positive
jumps `WjP` are empty, while thread `0` (rate `1/4 > xf`) keeps ALL of P0223's jumps `Wj` (in particular the clock jump
into thread `0` at round `2`, P0223's `curT_jump`). -/
theorem floor_split_par2 (ℓ : LossSeq 2) (φ : ℕ → ℕ → ℕ → Fin par2.K → Fin 1 → Bool) (ω : ℕ → RC par2) (T : ℕ) :
    Pool.P0255.WjP par2 ℓ (fun _ => true) φ (by norm_num) (by norm_num) (fun _ _ => by norm_num) ω T (1 / 8) 1 = ∅ ∧
    Pool.P0255.WjP par2 ℓ (fun _ => true) φ (by norm_num) (by norm_num) (fun _ _ => by norm_num) ω T (1 / 8) 0 =
      Pool.P0223.Wj par2 ℓ (fun _ => true) φ (by norm_num) (by norm_num) (fun _ _ => by norm_num) ω T 0 := by
  refine ⟨WjP_floor par2 ℓ _ φ _ _ _ ω T _ 1 (by norm_num [par2]), ?_⟩
  unfold Pool.P0255.WjP
  rw [if_neg (by norm_num [par2])]

/-- **`credit_DP` instantiates on `par2` with the floor strictly between the rates** (`xf = 1/8`); only the
run-dependent hypotheses remain as binders. -/
example (ℓ : LossSeq 2) (φ : ℕ → ℕ → ℕ → Fin par2.K → Fin 1 → Bool) (ω : ℕ → RC par2) (T : ℕ) (hT : 1 ≤ T)
    (hfit : ∀ t < T, Pool.P0176.Fits par2.Lv par2.sl (sp par2 ℓ ω (fun _ => true) φ t))
    (r : Fin 1 → ℕ → ℝ)
    (hint : ∀ a b, a ≤ b → b ≤ T →
      -Pool.P0154.isum (fun u => bPol par2 ℓ ω u - aPol par2 ℓ (fun _ => true) φ ω u) a b ≤
        0 + Pool.P0154.isum (fun _ => (0 : ℝ)) a b + 0 * Real.sqrt ((b : ℝ) - a))
    (hA : ∀ x t, t ≤ T → par2.E x < t → (∀ u, par2.E x ≤ u → u < t → x ∈ active par2 ℓ ω (fun _ => true) φ u) →
      Pool.P0154.isum (fun u => aPol par2 ℓ (fun _ => true) φ ω u) (par2.E x) t ≤
        Pool.P0154.isum (fun u => ℓr par2 ℓ u x) (par2.E x) t + r x t) :=
  credit_DP par2 ℓ (fun _ => true) φ (by norm_num) (by norm_num) (fun _ _ => by norm_num) ω T layOK_par2 hfit hT
    rates_jump.1 rates_jump.2.1 hfl_par2 (fun _ => 0) 0 0 (fun _ => le_rfl) le_rfl le_rfl hint r hA

end Pool.P0255.Tests
