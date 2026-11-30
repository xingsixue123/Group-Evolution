import Pool.P0227.HTrue
import Pool.P0224.Tests

/-!
# Tests (P0194's instance `par`, `wB = wE = 1/4`, with P0212's ALG: `η = 1`, `L = 1`, `N = 2`, `G = 1`, `γ = 1`)
-/

namespace Pool.P0227.Tests

open Pool.P0194 Pool.P0194.Tests Pool.P0212 Pool.P0227

/-- `9·e^{−5} < 1` (from P0224's `18·e^{−5} < 1`). -/
theorem bound9 : (((2 : ℕ) : ℝ) + 1) ^ 2 * Real.exp (-5) < 1 := by
  have h := Pool.P0224.Tests.bound_lt_one
  have hp := Real.exp_pos (-5)
  nlinarith

/-- **Non-vacuity of the good event** at `T = 2`, `κ = 1/2`, `Lc = 5`: its failure weight is `≤ 9e^{−5} < 1`
(`prob_not_goodHT`), so some coin prefix of length `2` lies in it. -/
theorem good_nonempty (ℓ : Pool.P0001.LossSeq 2) (ωs : Fin 1 → Bool)
    (φ : ℕ → ℕ → ℕ → Fin (withAlg par 1 1 2 1 1 (1 / 4) (fun _ _ => 0)).K → Fin 1 → Bool)
    (rc0 : RC (withAlg par 1 1 2 1 1 (1 / 4) (fun _ _ => 0))) :
    ∃ ω' : Fin 2 → RC (withAlg par 1 1 2 1 1 (1 / 4) (fun _ _ => 0)),
      Pool.P0149.StepGood (DT par 1 1 2 1 1 (1 / 4) (fun _ _ => 0) ℓ ωs φ rc0 (1 / 2)) (fun _ _ => true)
        (5 / (1 / 2)) 2 ω' := by
  classical
  by_contra hno
  push Not at hno
  have h2 := prob_not_goodHT (P := par) (η := 1) (L := 1) (N := 2) (G := 1) (γ := 1) (wE := 1 / 4)
    (ρr := fun _ _ => 0) (ℓ := ℓ) (ωs := ωs) (φ := φ) (rc0 := rc0) Pool.P0207.Tests.par_isLaw (by decide)
    (by norm_num) (by norm_num) one_pos (κ := 1 / 2) (by norm_num) (by norm_num) 5 2
  letI : Fintype (withAlg par 1 1 2 1 1 (1 / 4) (fun _ _ => 0)).AB.Y :=
    (withAlg par 1 1 2 1 1 (1 / 4) (fun _ _ => 0)).AB.fY
  letI : Fintype (withAlg par 1 1 2 1 1 (1 / 4) (fun _ _ => 0)).AB.Z :=
    (withAlg par 1 1 2 1 1 (1 / 4) (fun _ _ => 0)).AB.fZ
  rw [Finset.sum_congr rfl (fun x _ => by rw [if_neg (hno x), mul_one]), Pool.P0092.sum_wgt] at h2
  linarith [bound9]

/-- **`htrue_run` on an actual path of the good event** (not assuming it): on `par` at horizon `T = 2`, the run on the
coins of `good_nonempty`'s prefix satisfies `Σ_{[0,2)} aPol ≤ Σ_{[0,2)} (AR + slack) + 5/(1/2)`. **Instantiation check
only**: at `T = 2` with `Lc/κ = 10` this inequality holds on every path, so the good event plays no role here. -/
theorem htrue_on_good_path (ℓ : Pool.P0001.LossSeq 2) (ωs : Fin 1 → Bool)
    (φ : ℕ → ℕ → ℕ → Fin (withAlg par 1 1 2 1 1 (1 / 4) (fun _ _ => 0)).K → Fin 1 → Bool)
    (rc0 : RC (withAlg par 1 1 2 1 1 (1 / 4) (fun _ _ => 0))) :
    ∃ ω : ℕ → RC (withAlg par 1 1 2 1 1 (1 / 4) (fun _ _ => 0)),
      ∑ u ∈ Finset.Ico 0 2, aPol (withAlg par 1 1 2 1 1 (1 / 4) (fun _ _ => 0)) ℓ ωs φ ω u ≤
        ∑ u ∈ Finset.Ico 0 2, (AR par 1 1 2 1 1 (1 / 4) (fun _ _ => 0) ℓ ω ωs φ 2 u +
          slack par 1 1 2 1 1 (1 / 4) (fun _ _ => 0) ℓ ωs φ rc0 (1 / 2) ω u) + 5 / (1 / 2) := by
  obtain ⟨ω', hω'⟩ := good_nonempty ℓ ωs φ rc0
  refine ⟨Pool.P0203.extD _ rc0 ω', ?_⟩
  have hpre : Pool.P0203.pre _ (Pool.P0203.extD _ rc0 ω') 2 = ω' := by
    funext i; simp [Pool.P0203.pre, Pool.P0203.extD]; intro h; omega
  exact htrue_run par 1 1 2 1 1 (1 / 4) (fun _ _ => 0) ℓ ωs φ rc0 (by norm_num) (Pool.P0203.extD _ rc0 ω')
    (by rw [hpre]; exact hω') (by norm_num) le_rfl

/-- **The slack bound instantiates** on `par` at round `0` (all hypotheses discharged), and the support is at most
`|active| + 1 ≤ 2`. -/
theorem slack_round0 (ℓ : Pool.P0001.LossSeq 2) (ωs : Fin 1 → Bool)
    (φ : ℕ → ℕ → ℕ → Fin (withAlg par 1 1 2 1 1 (1 / 4) (fun _ _ => 0)).K → Fin 1 → Bool)
    (rc0 : RC (withAlg par 1 1 2 1 1 (1 / 4) (fun _ _ => 0)))
    (ω : ℕ → RC (withAlg par 1 1 2 1 1 (1 / 4) (fun _ _ => 0))) :
    slack par 1 1 2 1 1 (1 / 4) (fun _ _ => 0) ℓ ωs φ rc0 (1 / 2) ω 0 ≤
      2 * (1 + 2 / 2) + (1 / 4) / 1 + 1 / 2 * (2 * (1 / (1 / 4) + 1 / (4 * 2 * (1 / 4 * 1)))) := by
  have h := slack_le par 1 1 2 1 1 (1 / 4) (fun _ _ => 0) ℓ ωs φ rc0 (by decide) (by norm_num) (by norm_num) one_pos
    le_rfl (κ := 1 / 2) (by norm_num) ω (u := 0) (by norm_num)
  have hs := supp_le 1 1 (sA (withAlg par 1 1 2 1 1 (1 / 4) (fun _ _ => 0)) ℓ ω ωs φ 0)
    (active (withAlg par 1 1 2 1 1 (1 / 4) (fun _ _ => 0)) ℓ ω ωs φ 0)
  have hc : (active (withAlg par 1 1 2 1 1 (1 / 4) (fun _ _ => 0)) ℓ ω ωs φ 0).card ≤ 1 := by
    calc _ ≤ Fintype.card (Fin 1) := Finset.card_le_univ _
      _ = 1 := by simp
  have hs2 : (supp 1 1 (sA (withAlg par 1 1 2 1 1 (1 / 4) (fun _ _ => 0)) ℓ ω ωs φ 0)
      (active (withAlg par 1 1 2 1 1 (1 / 4) (fun _ _ => 0)) ℓ ω ωs φ 0) : ℝ) ≤ 2 := by
    exact_mod_cast (hs.trans (by omega))
  have hs0 : (0 : ℝ) ≤ supp 1 1 (sA (withAlg par 1 1 2 1 1 (1 / 4) (fun _ _ => 0)) ℓ ω ωs φ 0)
      (active (withAlg par 1 1 2 1 1 (1 / 4) (fun _ _ => 0)) ℓ ω ωs φ 0) := Nat.cast_nonneg _
  push_cast at h ⊢
  nlinarith

/-- **`slack_le` is informative** (positive control with small `γ`, large `N` and `G`): on `par` with `η = 1`,
`L = 1`, `N = G = 100`, `γ = 1/100`, `wE = 1/4`, `κ = 1/1000`, the slack at round 0 is at most
`2·(1/100 + 2/100) + (1/4)/100 + (1/1000)·2·(4 + 1/(4·100·(1/4·1/100))) = 0.0725 < 1`. -/
theorem slack_round0_small (ℓ : Pool.P0001.LossSeq 2) (ωs : Fin 1 → Bool)
    (φ : ℕ → ℕ → ℕ → Fin (withAlg par 1 1 100 100 (1 / 100) (1 / 4) (fun _ _ => 0)).K → Fin 1 → Bool)
    (rc0 : RC (withAlg par 1 1 100 100 (1 / 100) (1 / 4) (fun _ _ => 0)))
    (ω : ℕ → RC (withAlg par 1 1 100 100 (1 / 100) (1 / 4) (fun _ _ => 0))) :
    slack par 1 1 100 100 (1 / 100) (1 / 4) (fun _ _ => 0) ℓ ωs φ rc0 (1 / 1000) ω 0 < 1 := by
  have h := slack_le par 1 1 100 100 (1 / 100) (1 / 4) (fun _ _ => 0) ℓ ωs φ rc0 (by decide) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (κ := 1 / 1000) (by norm_num) ω (u := 0) (by norm_num)
  have hs := supp_le 1 1 (sA (withAlg par 1 1 100 100 (1 / 100) (1 / 4) (fun _ _ => 0)) ℓ ω ωs φ 0)
    (active (withAlg par 1 1 100 100 (1 / 100) (1 / 4) (fun _ _ => 0)) ℓ ω ωs φ 0)
  have hc : (active (withAlg par 1 1 100 100 (1 / 100) (1 / 4) (fun _ _ => 0)) ℓ ω ωs φ 0).card ≤ 1 := by
    calc _ ≤ Fintype.card (Fin 1) := Finset.card_le_univ _
      _ = 1 := by simp
  have hs2 : (supp 1 1 (sA (withAlg par 1 1 100 100 (1 / 100) (1 / 4) (fun _ _ => 0)) ℓ ω ωs φ 0)
      (active (withAlg par 1 1 100 100 (1 / 100) (1 / 4) (fun _ _ => 0)) ℓ ω ωs φ 0) : ℝ) ≤ 2 := by
    exact_mod_cast (hs.trans (by omega))
  have hs0 : (0 : ℝ) ≤ supp 1 1 (sA (withAlg par 1 1 100 100 (1 / 100) (1 / 4) (fun _ _ => 0)) ℓ ω ωs φ 0)
      (active (withAlg par 1 1 100 100 (1 / 100) (1 / 4) (fun _ _ => 0)) ℓ ω ωs φ 0) := Nat.cast_nonneg _
  push_cast at h ⊢
  nlinarith

end Pool.P0227.Tests
