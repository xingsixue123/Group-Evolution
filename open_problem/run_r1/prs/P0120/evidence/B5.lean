-- evidence: other Evidence.P0120_inst
import Pool.P0120.FOHz
import Pool.P0065.Threads

/-! Non-vacuity: all hypotheses of `prob_not_hz` are discharged at `D = 1`, `T = 1`, `s = 2`, `ι = Fin 1`,
zero losses; the conclusion is the theorem's bound `1·1·2·e^{−1}` at `x = 1`. -/

open Pool.P0095 Pool.P0065 Pool.P0105 Pool.P0112 Pool.P0115 Pool.P0120

open Classical in
theorem Evidence.P0120_inst (θ : ℝ) (R K : ℕ) (ωs : Fin 1 → Bool) (φ : ℕ → ℕ → ℕ → Fin K → Fin 1 → Bool)
    (ν : PMF (Fin 2)) (hν : ∀ z, (ν z).toReal = 1 / ((2 : ℕ) : ℝ)) :
    ∑ yy : Fin 1 → Fin 2, Pool.P0092.wgt ν yy *
      (if (∀ u < 1, (Vat (fun _ => 0) (fun _ => 0) θ R K 1 2 (fun _ => 1) (fun _ _ => 0) 2 (fun _ _ => 0)
            (occSort 2) ωs φ (extY 2 yy) u).card + 1 ≤ 2) ∧
          ¬ HzProp (fun _ => 0) (fun _ => 0) θ R K 1 2 (fun _ => 1) (fun _ _ => 0) 2 (fun _ _ => 0)
            (fun _ _ => 0) ωs φ 1 (fun _ => 0) 1 (extY 2 yy) then 1 else 0) ≤
        ((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) + 1) * Real.exp (-1) := by
  have hB : BtHyp 1 (fun _ => 1) := ⟨by norm_num, fun _ => by norm_num, fun r hr => by omega, rfl⟩
  have h := prob_not_hz (ι := Fin 1) (fun _ => 0) (fun _ => 0) θ R K 1 2 (fun _ => 1) (fun _ _ => 0) 2 (fun _ _ => 0) hB
    (by norm_num) (fun _ _ => by norm_num) (T := 1) (by simp) (fun _ _ => 0)
    (fun j a _ _ ha => by omega) (fun j a hj _ _ => by simp at hj; omega) ωs φ (fun _ => 0)
    (fun _ _ _ _ _ _ => rfl) (fun _ _ => le_rfl) (fun _ _ => by norm_num) ν hν (x := 1) (by norm_num)
  convert h using 4

#print axioms prob_not_hz
