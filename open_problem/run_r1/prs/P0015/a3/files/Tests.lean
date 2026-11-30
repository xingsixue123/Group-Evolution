import Pool.P0015.Reduction

/-!
# Tests for `QMachine` and the block machine (positive and negative controls)
-/

namespace Pool.P0015

open Pool.P0001

/-- The `K`-query machine that plays arm `i` and queries `Q` every day. -/
noncomputable abbrev constQ {n K : ℕ} (i : Fin n) (Q : Fin K → Fin n) : QMachine n K where
  State := Unit
  init := PMF.pure ()
  act _ _ := PMF.pure (i, Q)
  next _ _ _ _ := PMF.pure ()

lemma constQ_stateDist {n K : ℕ} (i : Fin n) (Q : Fin K → Fin n) (ℓ : LossSeq n) (t : ℕ) :
    (constQ i Q).stateDist ℓ t = PMF.pure () := by
  cases t <;> simp [QMachine.stateDist, constQ]

/-- Positive control: a constant machine loses exactly the loss of its played arm. -/
example {n K : ℕ} (i : Fin n) (Q : Fin K → Fin n) (ℓ : LossSeq n) (t : ℕ) :
    (constQ i Q).expLoss ℓ t = ((ℓ t i).toNat : ℝ) := by
  classical
  rw [QMachine.expLoss_eq, constQ_stateDist, E_pure]
  simp only [constQ, E_pure]

/-- Negative control: the queried arms' losses do not count. -/
example {n K : ℕ} (i : Fin n) (Q Q' : Fin K → Fin n) (ℓ : LossSeq n) (t : ℕ) :
    (constQ i Q).expLoss ℓ t = (constQ i Q').expLoss ℓ t := by
  classical
  rw [QMachine.expLoss_eq, QMachine.expLoss_eq, constQ_stateDist, constQ_stateDist, E_pure, E_pure]
  simp only [constQ, E_pure]

/-- With no queries, the block machine always pulls the played arm. -/
example {n B : ℕ} (hB : n ≤ B) (hB0 : 0 < B) (a : QAct n 0) (u p : Fin B) : pulled a u p = a.1 := by
  by_contra h
  obtain ⟨k, -⟩ := pulled_ne hB hB0 a u p h
  exact k.elim0

/-- 2 arms, B = 3, play arm 0, query arm 1, offset 0: arm 1 is pulled at its position 1. -/
example : pulled ((0 : Fin 2), ![(1 : Fin 2)]) (0 : Fin 3) 1 = 1 := by
  have h := pulled_pos (by norm_num : 2 ≤ 3) (by norm_num) ((0 : Fin 2), ![(1 : Fin 2)]) (0 : Fin 3)
    (1 : Fin 2)
  have hp : pos (by norm_num : 2 ≤ 3) (armOf ((0 : Fin 2), ![(1 : Fin 2)]) 1) (0 : Fin 3) = 1 := by
    decide
  rw [hp] at h
  rw [h]
  rfl

/-- At position 2 no queried arm sits, so the played arm 0 is pulled (negative control: the
block machine does not pull the queried arm everywhere). -/
example : pulled ((0 : Fin 2), ![(1 : Fin 2)]) (0 : Fin 3) 2 = 0 := by
  by_contra h
  obtain ⟨k, hk⟩ := pulled_ne (by norm_num : 2 ≤ 3) (by norm_num) ((0 : Fin 2), ![(1 : Fin 2)])
    (0 : Fin 3) 2 h
  fin_cases k
  revert hk
  decide

/-- States of the block machine for a constant 1-query machine, 2 arms, B = 3: 1·4·3·4. -/
example : Fintype.card (blockMachine (by norm_num : 2 ≤ 3) (by norm_num)
    (constQ (K := 1) (0 : Fin 2) ![1])).State = 48 := by
  rw [card_blockMachine]
  simp [constQ, Fintype.card_unit]

end Pool.P0015
