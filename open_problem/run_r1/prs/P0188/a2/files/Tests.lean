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

/-! ### The slot term on an occupied slot (P0181's `parO`) -/

/-- Weights of the occupied-slot instance: its single position is a slot. -/
theorem nSB_parO : nSB parO = 1 ∧ nE parO = 0 := by
  constructor <;> decide

/-- **Positive control of the slot term.** In `parO` copy 0 (arm 0) occupies the slot at round 0 and BASE pulls
arm 1, so the slot part at round 0 is `ℓ₀(0) − ℓ₀(1)`: nonzero whenever the two arms' losses differ. -/
theorem slotPart_parO (ℓ : LossSeq 2) (ω : ℕ → RC parO) (φ : ℕ → ℕ → ℕ → Fin parO.K → Fin 1 → Bool) :
    slotPart parO ℓ (fun _ => true) φ ω 0 0 = ((ℓ 0 0).toNat : ℝ) - ((ℓ 0 1).toNat : ℝ) := by
  have hm := mem0 ℓ ω φ
  have haux : (pool parO ℓ ω (fun _ => true) φ 0).aux = ∅ := rfl
  have hocc : occAt parO ℓ (fun _ => true) φ ω 0 0 = some 0 := by
    simp only [occAt]
    simp only [parO] at hm ⊢
    rw [if_pos hm, haux]
    simp
  have hb : bPol parO ℓ ω 0 = ((ℓ 0 1).toNat : ℝ) := by simp [bPol, cst]
  simp only [slotPart, posVal, hocc, hb]
  simp [parO]

/-- The rearranged identity at round 0 of `parO`, against arm 1: the whole excess loss over arm 1 is the slot term
(`nE = 0`, `nSB = 1`, BASE pulls arm 1). -/
theorem condLoss_sub_parO (ℓ : LossSeq 2) (ω : ℕ → RC parO) (φ : ℕ → ℕ → ℕ → Fin parO.K → Fin 1 → Bool) :
    condLoss parO ℓ (fun _ => true) φ ω 0 - ((ℓ 0 1).toNat : ℝ) =
      ((ℓ 0 0).toNat : ℝ) - ((ℓ 0 1).toNat : ℝ) := by
  rw [condLoss_sub parO ℓ (fun _ => true) φ (by show 0 < 1; norm_num) (by show 0 < 1; norm_num)]
  have hb : bPol parO ℓ ω 0 = ((ℓ 0 1).toNat : ℝ) := by simp [bPol, cst]
  rw [nSB_parO.1, nSB_parO.2, hb, Fin.sum_univ_one, slotPart_parO]
  simp

/-- A concrete loss sequence where the slot term is nonzero: arm 0 loses and arm 1 does not at round 0. -/
example (ω : ℕ → RC parO) (φ : ℕ → ℕ → ℕ → Fin parO.K → Fin 1 → Bool) :
    slotPart parO (fun _ i => decide (i = 0)) (fun _ => true) φ ω 0 0 = 1 := by
  rw [slotPart_parO]; simp

end Pool.P0188.Tests
