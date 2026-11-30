import Pool.P0233.Slot
import Pool.P0227.Tests
import Pool.P0228.Tests

/-!
# Tests for `AlgOK` of P0212's ALG

On P0194's instance `par` (and P0223's `parΛ`) with P0212's ALG: `η = 1`, `L = 1`, `N = 2`, `G = 1`, `γ = 1`,
`wE = 1/4`, `ρr = 0` (`δ = 0`).
-/

namespace Pool.P0233.Tests

open Finset Pool.P0194 Pool.P0194.Tests Pool.P0212 Pool.P0210

local notation "QA" => withAlg par 1 1 2 1 1 (1 / 4) (fun _ _ => 0)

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
      (vOK par 1 1 2 1 1 (1 / 4) (fun _ _ => 0) ℓ ωs φ rc0 2 (1 / 2) (extR (QA) rc0 ω))
      (ρOK 1 1 1 (1 / 4) (ι := Fin 1) 2 0 (1 / 2) 5) 0
      (rOK par 1 1 2 1 1 (1 / 4) (fun _ _ => 0) ℓ ωs φ rc0 2 0 (1 / 2) 5 (extR (QA) rc0 ω)) (extR (QA) rc0 ω) := by
  classical
  by_contra hno
  push Not at hno
  have h := prob_not_algOK par 1 1 2 1 1 (1 / 4) (fun _ _ => 0) ℓ ωs φ rc0 2 Pool.P0207.Tests.par_isLaw
    (by decide) one_pos le_rfl (fun _ _ => by simp) one_pos (by norm_num) (by norm_num) (by norm_num)
    (κ := 1 / 2) (by norm_num) (by norm_num) 5
  rw [Finset.sum_congr rfl (fun x _ => by rw [if_neg (hno x), mul_one])] at h
  erw [Pool.P0228.sum_pw (QA) Pool.P0207.Tests.par_isLaw (by decide) 2] at h
  linarith [bound27]

/-- **`vOK_le` instantiates** at round `0` (all hypotheses discharged): ALG's budget is at most
`(1/2)·VR + (|active| + 1)·(1 + 1 + (1/2)·(4 + 1/2)) + 1/4`. -/
example (ℓ : Pool.P0001.LossSeq 2) (ωs : Fin 1 → Bool) (φ : ℕ → ℕ → ℕ → Fin (QA).K → Fin 1 → Bool)
    (rc0 : RC (QA)) (ω : ℕ → RC (QA)) :=
  vOK_le par 1 1 2 1 1 (1 / 4) (fun _ _ => 0) ℓ ωs φ rc0 2 (by decide) (by norm_num) (by norm_num) one_pos le_rfl
    (κ := 1 / 2) (by norm_num) ω (u := 0) (by norm_num)

local notation "QΛ" => withAlg Pool.P0223.Tests.parΛ 1 1 2 1 1 (1 / 4) (fun _ _ => 0)

/-- **Joint satisfiability of `slot_expect_alg`'s parameter hypotheses** on P0223's `parΛ` (one copy, one thread,
`Λ = 1`, `cB·wB = 1`) with P0212's ALG at `T = 2`, `Ls = 1`, `κ = 1/2`, `Lc = 5`: every hypothesis is discharged
(the conclusion is not evaluated). -/
example (ℓ : Pool.P0001.LossSeq 2) (φ : ℕ → ℕ → ℕ → Fin (QΛ).K → Fin 1 → Bool) (rc0 : RC (QΛ)) :=
  slot_expect_alg Pool.P0223.Tests.parΛ 1 1 2 1 1 (1 / 4) (fun _ _ => 0) ℓ (fun _ => true) φ rc0
    (by unfold withAlg; norm_num) (by unfold withAlg; norm_num) (fun _ _ => by unfold withAlg; norm_num) Pool.P0228.Tests.isLaw_parΛ (by decide) 2 (by norm_num)
    (Ls := 1) one_pos (by unfold withAlg; norm_num) Pool.P0223.Tests.layOK_parΛ (fun _ => by unfold withAlg; norm_num)
    (fun _ => by unfold withAlg; norm_num)
    (fun i j _ => le_of_eq (by congr 1; exact Subsingleton.elim (α := Fin 1) _ _)) (by unfold withAlg; norm_num)
    (fun _ _ => by unfold withAlg; norm_num)
    one_pos le_rfl (fun _ _ => by simp) one_pos (by norm_num) (by norm_num) (by norm_num)
    (κ := 1 / 2) (by norm_num) (by norm_num) (Lc := 5) (by norm_num)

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

end Pool.P0233.Tests
