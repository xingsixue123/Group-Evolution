-- evidence: other Ev.polylogPenaltyAt_neg_one
import Pool.P0001.Targets

open Pool.P0001

/-- For `α = -1` the lower-bound target `PolylogPenaltyAt` holds vacuously: for `T ≥ 2`,
`⌊T ^ (-1)⌋₊ = 0`, and there is no machine on `0` arms (its action law would be a `PMF (Fin 0)`). -/
theorem Ev.polylogPenaltyAt_neg_one : PolylogPenaltyAt (-1) := by
  intro C k
  refine ⟨1, one_pos, 2, ?_⟩
  intro T hT M
  exfalso
  have hT' : (1 : ℝ) < T := by exact_mod_cast (by omega : 1 < T)
  have hlt : (T : ℝ) ^ (-1 : ℝ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hT' (by norm_num)
  have h0 : ⌊(T : ℝ) ^ (-1 : ℝ)⌋₊ = 0 := Nat.floor_eq_zero.2 hlt
  obtain ⟨s, -⟩ := M.init.support_nonempty
  obtain ⟨a, -⟩ := (M.act 0 s).support_nonempty
  have := a.isLt
  omega
