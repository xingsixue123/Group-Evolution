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
* `hypI_evict_instance` (positive control for the bridge): with the finite copy type `Fin 4` (one copy
  per pair (thread `j < 2`, entry `a < 2`)), every hypothesis of `hypI_evict` holds, so the theorem
  applies to a concrete finite process (it is not vacuous).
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

/-- Four copies: copy `c` has entry `c % 2` and thread `c / 2`. -/
def Ec : Fin 4 → ℕ := fun c => c.val % 2
def Thc : Fin 4 → ℕ := fun c => c.val / 2
/-- The comparator copy for thread `j` and entry `a`. -/
def cst : ℕ → ℕ → Fin 4 := fun j a => ⟨(2 * j + a) % 4, Nat.mod_lt _ (by norm_num)⟩

lemma cst_E : ∀ j a, j ≤ 2 - 1 → Bx j ∣ a → a < 2 → Ec (cst j a) = a := by
  intro j a hj _ ha
  interval_cases j <;> interval_cases a <;> rfl

lemma cst_thr : ∀ j a, j ≤ 2 - 1 → Bx j ∣ a → a < 2 → Thc (cst j a) = j := by
  intro j a hj _ ha
  interval_cases j <;> interval_cases a <;> rfl

/-- All hypotheses of `hypI_evict` are met by a concrete finite instance. -/
lemma hypI_evict_instance (ωs : Fin 4 → Bool) (φ : ℕ → ℕ → ℕ → Fin 1 → Fin 4 → Bool) :
    Pool.P0056.HypI (2 - 1) Bx 2 (fun j a =>
      evict Ec Thc (fun _ _ => (0 : ℝ)) 0 1 1 2 2 Bx (fun _ _ => 0) 2 cst ωs φ j a) :=
  hypI_evict (E := Ec) (thr0 := Thc) (C := fun _ _ => (0 : ℝ)) (θ := 0) (R := 1) (K := 1) (D := 2)
    (Lv := 2) (Bt := Bx) (lev := fun _ _ => 0) btHyp_example
    (fun k => by unfold Bx; simp) (by norm_num) (fun _ _ => by norm_num) (T := 2) (by decide)
    cst cst_E cst_thr ωs φ

end Pool.P0065.Tests
