import Pool.P0243.Slot
import Pool.P0243.Budget
import Pool.P0240.Tests
import Pool.P0228.Tests

/-!
# Tests for `AlgOK` and the budget of P0225's `withAlgG` (with `ρ⋆`)

On P0194's instance `par` (and P0223's `parΛ`) with P0225's withAlgG ALG: `η = 1`, `L = 1`, `N = 2`, `G = 1`, `γ = 1`,
`wE = 1/4`, and P0225's self-rounding perturbation `ρ⋆` with `ε = 1/2` (`δ = 1/2`).
-/

namespace Pool.P0243.Tests

open Finset Pool.P0194 Pool.P0194.Tests Pool.P0212 Pool.P0210

local notation "RS" => Pool.P0225.ρStar 1 1 2 1 1 (1 / 4) (1 / 2)

local notation "QA" => Pool.P0225.withAlgG par 1 1 2 1 1 (1 / 4) RS

/-- `(1 + 2)·(2+1)²·e^{−5} = 27e^{−5} < 1`. -/
theorem bound27 : ((Fintype.card (Fin 1) : ℝ) + 2) * ((((2 : ℕ) : ℝ) + 1) ^ 2 * Real.exp (-5)) < 1 := by
  have h1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have h5 : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
  have h2 : (27 : ℝ) < Real.exp 5 := by
    rw [h5]
    have : (2.7 : ℝ) ^ 5 < Real.exp 1 ^ 5 := by gcongr
    linarith [show (27 : ℝ) < 2.7 ^ 5 by norm_num]
  rw [Real.exp_neg]
  have hpos := Real.exp_pos 5
  rw [show ((Fintype.card (Fin 1) : ℝ) + 2) * ((((2 : ℕ) : ℝ) + 1) ^ 2 * (Real.exp 5)⁻¹) = 27 / Real.exp 5 by
    simp only [Fintype.card_fin]; push_cast; field_simp; ring]
  rw [div_lt_one hpos]; exact h2

/-- **`AlgOK` holds on some path (derived, not assumed).** At `T = 2`, `κ = 1/2`, `Lc = 5`, `prob_not_algOK` bounds
the failure weight by `27e^{−5} < 1`, and the path weights sum to `1`, so some coin prefix of length `2` has P0228's
`AlgOK` with ALG's budgets. Non-vacuity of the conclusion of `prob_not_algOK`; at `T = 2` the inequalities are not
informative (the constant `ρOK` exceeds `2`). -/
theorem algOK_nonempty (ℓ : Pool.P0001.LossSeq 2) (ωs : Fin 1 → Bool)
    (φ : ℕ → ℕ → ℕ → Fin (QA).K → Fin 1 → Bool) (rc0 : RC (QA)) :
    ∃ ω : Fin 2 → RC (QA), Pool.P0228.AlgOK (QA) ℓ ωs φ 2
      (vOK par 1 1 2 1 1 (1 / 4) RS ℓ ωs φ rc0 2 (1 / 2) (extR (QA) rc0 ω))
      (ρOK 1 1 1 (1 / 4) (ι := Fin 1) 2 (1 / 2) (1 / 2) 5) 0
      (rOK par 1 1 2 1 1 (1 / 4) RS ℓ ωs φ rc0 2 (1 / 2) (1 / 2) 5 (extR (QA) rc0 ω)) (extR (QA) rc0 ω) := by
  classical
  by_contra hno
  push Not at hno
  have h := prob_not_algOK par 1 1 2 1 1 (1 / 4) RS ℓ ωs φ rc0 2 Pool.P0207.Tests.par_isLaw
    (by decide) one_pos (δ := 1 / 2) (by norm_num)
    (fun σ V ch bit => Pool.P0225.abs_ρStar_le 1 1 2 1 1 (1 / 4) (1 / 2) (by norm_num) zero_le_one σ V ch bit) one_pos (by norm_num) (by norm_num) (by norm_num)
    (κ := 1 / 2) (by norm_num) (by norm_num) 5
  rw [Finset.sum_congr rfl (fun x _ => by rw [if_neg (hno x), mul_one])] at h
  erw [Pool.P0228.sum_pw (QA) Pool.P0207.Tests.par_isLaw (by decide) 2] at h
  linarith [bound27]

/-- **`vOK_le` instantiates** at round `0` (all hypotheses discharged): ALG's budget is at most
`(1/2)·VR + (|active| + 1)·(1 + 1 + (1/2)·(4 + 1/2)) + 1/4`. -/
example (ℓ : Pool.P0001.LossSeq 2) (ωs : Fin 1 → Bool) (φ : ℕ → ℕ → ℕ → Fin (QA).K → Fin 1 → Bool)
    (rc0 : RC (QA)) (ω : ℕ → RC (QA)) :=
  vOK_le par 1 1 2 1 1 (1 / 4) RS ℓ ωs φ rc0 2 (by decide) (by norm_num) (by norm_num) one_pos le_rfl
    (κ := 1 / 2) (by norm_num) ω (u := 0) (by norm_num)

local notation "QΛ" => Pool.P0225.withAlgG Pool.P0223.Tests.parΛ 1 1 2 1 1 (1 / 4) RS

/-- **Joint satisfiability of `slot_expect_alg`'s parameter hypotheses** on P0223's `parΛ` (one copy, one thread,
`Λ = 1`, `cB·wB = 1`) with P0225's withAlgG ALG at `T = 2`, `Ls = 1`, `κ = 1/2`, `Lc = 5`: every hypothesis is discharged
(the conclusion is not evaluated). -/
example (ℓ : Pool.P0001.LossSeq 2) (φ : ℕ → ℕ → ℕ → Fin (QΛ).K → Fin 1 → Bool) (rc0 : RC (QΛ)) :=
  slot_expect_alg Pool.P0223.Tests.parΛ 1 1 2 1 1 (1 / 4) RS ℓ (fun _ => true) φ rc0
    (by unfold Pool.P0225.withAlgG; norm_num) (by unfold Pool.P0225.withAlgG; norm_num) (fun _ _ => by unfold Pool.P0225.withAlgG; norm_num) Pool.P0228.Tests.isLaw_parΛ (by decide) 2 (by norm_num)
    (Ls := 1) one_pos (by unfold Pool.P0225.withAlgG; norm_num) Pool.P0223.Tests.layOK_parΛ (fun _ => by unfold Pool.P0225.withAlgG; norm_num)
    (fun _ => by unfold Pool.P0225.withAlgG; norm_num)
    (fun i j _ => le_of_eq (by congr 1; exact Subsingleton.elim (α := Fin 1) _ _)) (by unfold Pool.P0225.withAlgG; norm_num)
    (fun _ _ => by unfold Pool.P0225.withAlgG; norm_num)
    one_pos (δ := 1 / 2) (by norm_num)
    (fun σ V ch bit => Pool.P0225.abs_ρStar_le 1 1 2 1 1 (1 / 4) (1 / 2) (by norm_num) zero_le_one σ V ch bit) one_pos (by norm_num) (by norm_num) (by norm_num)
    (κ := 1 / 2) (by norm_num) (by norm_num) (Lc := 5) (by norm_num)

/-- **`budget_sum` instantiates** on `par` with the `ρ⋆` ALG at `T = 2`, `κ = 1/2`, on `[0, 2)`: every hypothesis
discharged (joint satisfiability). -/
example (ℓ : Pool.P0001.LossSeq 2) (ωs : Fin 1 → Bool) (φ : ℕ → ℕ → ℕ → Fin (QA).K → Fin 1 → Bool)
    (rc0 : RC (QA)) :=
  budget_sum par 1 1 2 1 1 (1 / 4) RS ℓ ωs φ rc0 2 Pool.P0207.Tests.par_isLaw (by decide) zero_le_one
    (by norm_num) (by norm_num) one_pos le_rfl (κ := 1 / 2) (by norm_num) (by norm_num) (a := 0) (b := 2)
    (by norm_num) le_rfl

/-- **The budget constant is small at small `η`, `γ`, `κ` and large `N`, `G`** (positive control that `Cb` is
informative): with one active copy (`S = 1`), `η = γ = 1/100`, `N = G = 100`, `wE = 1/4`, `κ = 1/1000`,
`Cb = 2·(0.025 + 0.03 + 0.005) + 0.0025 = 0.1225 < 1/5`. -/
theorem Cb_small : Cb (1 / 100) 100 100 (1 / 100) (1 / 4) 1 (1 / 1000) < 1 / 5 := by
  unfold Cb; norm_num

/-- **Negative control: `AlgOK` is not automatic.** With a negative interval constant (`ρ₀ = −1`) and any budgets `v`, `r`,
`AlgOK` fails on EVERY path: its first clause on the empty interval `[0, 0)` asks
`0 ≤ ρ₀`. So the event bounded by `prob_not_algOK` constrains `ρ₀` (here `ρOK ≥ 0`, `ρOK_nonneg`). This does not show
that `AlgOK` with ALG's budgets binds on some path (no informative-regime instance is provided). -/
theorem algOK_fails_neg (ℓ : Pool.P0001.LossSeq 2) (ωs : Fin 1 → Bool)
    (φ : ℕ → ℕ → ℕ → Fin (QA).K → Fin 1 → Bool) (v : ℕ → ℝ) (r : Fin 1 → ℕ → ℝ) (ω : ℕ → RC (QA)) :
    ¬ Pool.P0228.AlgOK (QA) ℓ ωs φ 2 v (-1) 0 r ω := by
  intro h
  have := h.1 0 0 le_rfl (by norm_num)
  simp [Pool.P0154.isum] at this
  linarith

end Pool.P0243.Tests
