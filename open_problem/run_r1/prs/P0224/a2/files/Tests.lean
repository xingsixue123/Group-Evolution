import Pool.P0224.True
import Pool.P0207.Tests

/-!
# Tests for P0224 (P0194's instance `par`, `wB = wE = 1/4`, with P0212's ALG)
-/

namespace Pool.P0224.Tests

open Pool.P0194 Pool.P0194.Tests Pool.P0212 Pool.P0224

/-- Unit test of the grid rounding from below: `1/2 − 1/3 ≤ ⌊3·½⌋/3`. -/
theorem floor_below : (1 : ℝ) / 2 - 1 / 3 ≤ ((⌊(3 : ℝ) * (1 / 2)⌋₊ : ℕ) : ℝ) / 3 := by
  have := floor_div_ge 3 (by norm_num) (1 / 2) (by norm_num)
  simpa using this

/-- `e^5 > 18`, so `2·(2+1)²·e^{−5} < 1`. -/
theorem bound_lt_one : 2 * (((2 : ℕ) : ℝ) + 1) ^ 2 * Real.exp (-5) < 1 := by
  have h1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have h5 : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
  have h2 : (18 : ℝ) < Real.exp 5 := by
    rw [h5]
    have : (2.7 : ℝ) ^ 5 < Real.exp 1 ^ 5 := by gcongr
    linarith [show (18 : ℝ) < 2.7 ^ 5 by norm_num]
  rw [Real.exp_neg]
  have hpos := Real.exp_pos 5
  rw [show 2 * (((2 : ℕ) : ℝ) + 1) ^ 2 * (Real.exp 5)⁻¹ = 18 / Real.exp 5 by push_cast; field_simp; ring]
  rw [div_lt_one hpos]; exact h2

/-- **Non-vacuity of the good event** on `par` at `T = 2`, `Lc = 5`: some coin prefix of length 2 lies in `DA`'s good
event (its failure probability is `≤ 18e^{−5} < 1` by `prob_not_goodDA`). -/
theorem good_nonempty (ℓ : Pool.P0001.LossSeq 2) (ωs : Fin 1 → Bool)
    (φ : ℕ → ℕ → ℕ → Fin (withAlg par 1 1 2 1 1 (1 / 4) (fun _ _ => 0)).K → Fin 1 → Bool)
    (rc0 : RC (withAlg par 1 1 2 1 1 (1 / 4) (fun _ _ => 0))) :
    ∃ ω' : Fin 2 → RC (withAlg par 1 1 2 1 1 (1 / 4) (fun _ _ => 0)),
      Pool.P0158.GoodV (DA par 1 1 2 1 1 (1 / 4) (fun _ _ => 0) ℓ ωs φ rc0 Pool.P0207.Tests.par_isLaw (by decide))
        (fun _ _ => true) (fun _ => (1 + 1 / ((2 : ℕ) * 1)) / (1 / 4))
        (fun _ _ => (1 + 1 / ((2 : ℕ) * 1)) / (1 / 4)) 5 2 ω' := by
  classical
  by_contra hno
  push Not at hno
  have h2 := prob_not_goodDA par 1 1 2 1 1 (1 / 4) (fun _ _ => 0) ℓ ωs φ rc0 Pool.P0207.Tests.par_isLaw
    (by decide) one_pos (by norm_num) (by norm_num) (by norm_num) (Lc := 5) (by norm_num) 2
  letI : Fintype (withAlg par 1 1 2 1 1 (1 / 4) (fun _ _ => 0)).AB.Y :=
    (withAlg par 1 1 2 1 1 (1 / 4) (fun _ _ => 0)).AB.fY
  letI : Fintype (withAlg par 1 1 2 1 1 (1 / 4) (fun _ _ => 0)).AB.Z :=
    (withAlg par 1 1 2 1 1 (1 / 4) (fun _ _ => 0)).AB.fZ
  rw [Finset.sum_congr rfl (fun x _ => by rw [if_neg (hno x), mul_one]), Pool.P0092.sum_wgt] at h2
  linarith [bound_lt_one]

/-- **`htrue_const` on an actual path of the good event** (not assuming it): at horizon `T = 2` on `par`, the run on the
coins of `good_nonempty`'s prefix satisfies `Σ_{[0,2)} aPol ≤ Σ_{[0,2)} AR + Ψ`. -/
theorem htrue_on_good_path (ℓ : Pool.P0001.LossSeq 2) (ωs : Fin 1 → Bool)
    (φ : ℕ → ℕ → ℕ → Fin (withAlg par 1 1 2 1 1 (1 / 4) (fun _ _ => 0)).K → Fin 1 → Bool)
    (rc0 : RC (withAlg par 1 1 2 1 1 (1 / 4) (fun _ _ => 0))) :
    ∃ ω : ℕ → RC (withAlg par 1 1 2 1 1 (1 / 4) (fun _ _ => 0)),
      ∑ u ∈ Finset.Ico 0 2, aPol (withAlg par 1 1 2 1 1 (1 / 4) (fun _ _ => 0)) ℓ ωs φ ω u ≤
        ∑ u ∈ Finset.Ico 0 2, AR par 1 1 2 1 1 (1 / 4) (fun _ _ => 0) ℓ ω ωs φ 2 u +
          (Pool.P0158.widV (2 * ((1 + 1 / ((2 : ℕ) * 1)) / (1 / 4))) ((1 + 1 / ((2 : ℕ) * 1)) / (1 / 4)) 5 +
            ∑ u ∈ Finset.range 2, biasR par 1 1 2 1 1 (1 / 4) (fun _ _ => 0) ℓ ωs φ ω u) := by
  obtain ⟨ω', hω'⟩ := good_nonempty ℓ ωs φ rc0
  refine ⟨Pool.P0203.extD _ rc0 ω', ?_⟩
  have hpre : Pool.P0203.pre _ (Pool.P0203.extD _ rc0 ω') 2 = ω' := by
    funext i; simp [Pool.P0203.pre, Pool.P0203.extD]; intro h; omega
  have := htrue_const par 1 1 2 1 1 (1 / 4) (fun _ _ => 0) ℓ ωs φ rc0 Pool.P0207.Tests.par_isLaw (by decide) one_pos
    (by norm_num) (by norm_num) le_rfl (Lc := 5) (by norm_num) 2 (by norm_num) (Pool.P0203.extD _ rc0 ω')
    (by rw [hpre]; exact hω') 0 2 (by norm_num) le_rfl
  exact_mod_cast this

/-- Instantiation of the per-round bounds `ARp_le`, `aPolX_le_meanA`, `meanV_le` on `par` at the first round (the
learner-time hypothesis is discharged, not assumed). -/
example (ℓ : Pool.P0001.LossSeq 2) (ωs : Fin 1 → Bool)
    (φ : ℕ → ℕ → ℕ → Fin (withAlg par 1 1 2 1 1 (1 / 4) (fun _ _ => 0)).K → Fin 1 → Bool)
    (rc0 : RC (withAlg par 1 1 2 1 1 (1 / 4) (fun _ _ => 0)))
    (ω : ℕ → RC (withAlg par 1 1 2 1 1 (1 / 4) (fun _ _ => 0))) (z : RC (withAlg par 1 1 2 1 1 (1 / 4) (fun _ _ => 0))) :
    True := by
  have hk : (σX par 1 1 2 1 1 (1 / 4) (fun _ _ => 0) ℓ ωs φ rc0 0 (Pool.P0203.pre _ ω 0)).k < 2 ^ 1 := by
    rw [σX_pre par 1 1 2 1 1 (1 / 4) (fun _ _ => 0) ℓ ωs φ rc0 ω 0, sA_k]
    simp [kE]
  have h1 := ARp_le par 1 1 2 1 1 (1 / 4) (fun _ _ => 0) ℓ ωs φ rc0 one_pos (by norm_num) (by norm_num) 0
    (Pool.P0203.pre _ ω 0) hk z
  have h2 := aPolX_le_meanA par 1 1 2 1 1 (1 / 4) (fun _ _ => 0) ℓ ωs φ rc0 Pool.P0207.Tests.par_isLaw (by decide)
    one_pos (by norm_num) (by norm_num) le_rfl 0 (Pool.P0203.pre _ ω 0) hk
  have h3 := meanV_le par 1 1 2 1 1 (1 / 4) (fun _ _ => 0) ℓ ωs φ rc0 Pool.P0207.Tests.par_isLaw (by decide)
    one_pos (by norm_num) (by norm_num) 0 (Pool.P0203.pre _ ω 0) hk
  trivial

end Pool.P0224.Tests
