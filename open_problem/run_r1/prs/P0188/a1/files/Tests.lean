import Pool.P0188.Sum
import Pool.P0181.Tests

open Pool.P0001 Pool.P0050 Pool.P0181 Pool.P0181.Tests Pool.P0188 Finset

namespace Pool.P0188.Tests

/-- The all-BASE instance: one BASE position, no exploitation position. -/
theorem nSB_base : nSB (par false true (by simp)) = 1 ∧ nE (par false true (by simp)) = 0 := by
  constructor <;> decide

/-- The all-exploitation instance: the weights are the other way round. -/
theorem nE_exp : nSB (par false false (by simp)) = 0 ∧ nE (par false false (by simp)) = 1 := by
  constructor <;> decide

/-- Positive control of `regret_split`: in the all-BASE instance (BASE always pulls arm 1) the expected loss over
any horizon is exactly arm 1's loss, so the regret against arm 1 is `0`. -/
theorem regret_base_arm1 (ℓ : LossSeq 2) (ωs : Fin 1 → Bool)
    (φ : ℕ → ℕ → ℕ → Fin (par false true (by simp)).K → Fin 1 → Bool) (T : ℕ) :
    Ex (par false true (by simp)) (0, 0, (), ()) T
        (fun ω => ∑ u ∈ range T, lossAt (par false true (by simp)) ℓ ωs φ ω u) -
      ∑ u ∈ range T, ((ℓ u 1).toNat : ℝ) = 0 := by
  rw [regret_split _ ℓ ωs φ (by show 0 < 1; norm_num) (by show 0 < 1; norm_num)]
  refine Finset.sum_eq_zero fun u _ => ?_
  have hb : ∀ ω, bPol (par false true (by simp)) ℓ ω u = ((ℓ u 1).toNat : ℝ) := fun ω => by
    simp [bPol]
  have hs : ∀ ω y, slotPart (par false true (by simp)) ℓ ωs φ ω u y = 0 := fun ω y => by
    simp [slotPart]
  simp only [hb, hs, nSB_base.1, sub_self, mul_zero, add_zero, Finset.sum_const_zero]
  rw [nSB_base.2]
  simp [Ex]

end Pool.P0188.Tests
