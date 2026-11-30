-- evidence: other Ev.meanOnly_control
import Pool.P0100.Tests

open Real Pool.P0092

/-- A negative control that isolates the conditional-mean hypothesis: increment `D ≡ 1` with variance budget
`vD ≡ 1` (so `hbd` holds for `κ = 1/2` and `hvar` holds with equality), only `hmean` fails, and the tail at
`x = 1`, `T = 4` is `1 > exp(−1)`. -/
theorem Ev.meanOnly_control :
    (∀ s (ω : Fin s → Bool), ∑ z, (Pool.P0016.bern (1 / 2) (by norm_num) (by norm_num) z).toReal *
        Pool.P0100.one s (Fin.snoc ω z) ^ 2 ≤ (fun _ _ => (1 : ℝ)) s ω) ∧
    probGe (Pool.P0016.bern (1 / 2) (by norm_num) (by norm_num)) 4
      (fun ω => runSum Pool.P0100.one 4 ω - (1 / 2) * Pool.P0100.runV (fun _ _ => (1 : ℝ)) 4 ω) (1 / (1 / 2)) = 1 ∧
    exp (-1) < 1 := by
  refine ⟨?_, ?_, Real.exp_lt_one_iff.2 (by norm_num)⟩
  · intro s ω
    simp only [Pool.P0100.one, one_pow, mul_one]
    rw [sum_toReal_one]
  · unfold probGe
    have h : ∀ ω : Fin 4 → Bool, (1 / (1 / 2) : ℝ) ≤
        runSum Pool.P0100.one 4 ω - (1 / 2) * Pool.P0100.runV (fun _ _ => (1 : ℝ)) 4 ω := by
      intro ω; rw [Pool.P0100.runSum_one, Pool.P0100.runV_const]; norm_num
    simp only [h, ite_true, mul_one]
    exact sum_wgt _ 4
