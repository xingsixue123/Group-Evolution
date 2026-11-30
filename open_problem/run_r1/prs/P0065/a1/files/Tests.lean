import Pool.P0065.Threads

/-!
# Tests for the threaded pool process

* `btHyp_example`: two threads with epochs of 2 and 1 units satisfy `BtHyp`.
* `canonT_two`, `canonT_one`: at unit 2 the coarse thread starts an epoch (`canonT 2 = 0`); at unit 1
  only the fine thread does (`canonT 1 = 1`).
* `curT_inherited` (positive control): a copy entering the fine thread at unit 1 is in the coarse thread
  from unit 2 on (inheritance at the restart).
* `curT_not_inherited` (negative control): a copy entering the fine thread at unit 0 is still in the
  fine thread at unit 1 (no restart there).
-/

namespace Pool.P0065.Tests

open Pool.P0065

def Bx : ℕ → ℕ := fun r => if r = 0 then 2 else 1

lemma btHyp_example : BtHyp 2 Bx where
  hD := by norm_num
  pos r := by unfold Bx; split_ifs <;> norm_num
  dvd r hr := by
    have : r = 0 := by omega
    subst this; decide
  last := by decide

lemma canonT_two : canonT 2 Bx 2 = 0 := by
  unfold canonT
  rw [Nat.find_eq_zero]
  left; decide

lemma canonT_one : canonT 2 Bx 1 = 1 := by
  unfold canonT
  rw [Nat.find_eq_iff]
  refine ⟨Or.inr le_rfl, fun m hm => ?_⟩
  have : m = 0 := by omega
  subst this
  simp only [not_or]
  exact ⟨by decide, by norm_num⟩

/-- A single copy (type `Fin 1`), entering thread `thr` at unit `ent`. -/
def Ex (ent : ℕ) : Fin 1 → ℕ := fun _ => ent
def Tx (thr : ℕ) : Fin 1 → ℕ := fun _ => thr

lemma curT_inherited : curT (Ex 1) (Tx 1) 2 Bx 0 2 = 0 := by
  rw [curT_succ (by simp [Ex]), curT_of_le (by simp [Ex]), canonT_two]
  simp [Tx]

lemma curT_not_inherited : curT (Ex 0) (Tx 1) 2 Bx 0 1 = 1 := by
  rw [curT_succ (by simp [Ex]), curT_of_le (by simp [Ex]), canonT_one]
  simp [Tx]

end Pool.P0065.Tests
