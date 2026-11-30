import Pool.P0157.AnyBase1

open Pool.P0001 Pool.P0055 Pool.P0144

namespace Pool.P0157.Tests

/-- The generic theorem at P0144's rate recovers P0144's `anyM_regret_le`. -/
example (F : Family) (C' : ℝ) (k' : ℕ) (hF : RegretBound F fun n T => C' * rate n T * Real.log (n * T) ^ k')
    (n T : ℕ) (hn : 1 ≤ n) (hnT : n ≤ T) (ℓ : LossSeq n) (m : ℕ) (hm : m ≤ T) :
    regret (anyM F n T hn) ℓ m ≤ (Nat.log 2 T + 1) * (max C' 0 * rate n m * Real.log (n * T) ^ k' + n) :=
  anyM_regret_le_r F rate (fun hn hm => rate_nonneg hn hm) (fun hn ha hab => rate_mono hn ha hab) C' k' hF n T hn
    hnT ℓ m hm

/-- `rate1` drops P0144's `n√m` term: `rate = rate1 + n√m`. -/
example (n m : ℝ) : rate n m = rate1 n m + n * Real.sqrt m := rfl

/-- Negative control: for `n, m > 0`, `rate1` is strictly smaller than P0144's `rate`. -/
example : rate1 1 1 < rate 1 1 := by
  simp [rate1, rate]

/-- `rate1 8 27 = 18` (`8^{1/3} = 2`, `27^{2/3} = 9`). -/
example : rate1 8 27 = 18 := by
  unfold rate1
  have h8 : (8 : ℝ) ^ ((1 : ℝ) / 3) = 2 := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
  have h27 : (27 : ℝ) ^ ((2 : ℝ) / 3) = 9 := by
    rw [show (27 : ℝ) = 3 ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
  rw [h8, h27]; norm_num

/-- The packaged statement. -/
example : SubBaseRate1 := subBaseRate1

end Pool.P0157.Tests
