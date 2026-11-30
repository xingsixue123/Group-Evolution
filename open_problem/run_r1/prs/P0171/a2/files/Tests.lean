import Pool.P0171.VarT

/-!
# Tests for P0171

* `tight`: a copy entering thread 1 at unit 0 (`Bt 0 = 2`, `Bt 1 = 1`, `D = 2`) is in thread 1 at units 0 and 1 and
  then in thread 0, so `card_curT_eq_le`'s bound `Bt 0 = 2` is attained.
* Negative control `before_entry`: before its entry (`E c = 10`) a copy is counted in its entry thread for 10 > 2
  units, so the hypothesis `E c ≤ a` cannot be dropped.
-/

namespace Pool.P0171.Tests
open Pool.P0065 Pool.P0171

def Bx : ℕ → ℕ := fun r => if r = 0 then 2 else 1

lemma canon1 : canonT 2 Bx 1 = 1 := by
  unfold canonT
  rw [Nat.find_eq_iff]
  refine ⟨Or.inl (by simp [Bx]), fun m hm => ?_⟩
  have : m = 0 := by omega
  subst this; simp [Bx]

lemma canon2 : canonT 2 Bx 2 = 0 := by
  unfold canonT
  rw [Nat.find_eq_iff]
  exact ⟨Or.inl (by simp [Bx]), fun m hm => by omega⟩

/-- A copy entering thread 1 at unit 0 is in thread 1 at units 0 and 1, then thread 0: the bound `Bt 0 = 2` is
attained. -/
theorem tight :
    ((Finset.Ico 0 4).filter fun x => curT (fun _ : Fin 1 => 0) (fun _ => 1) 2 Bx 0 x = 1).card = Bx 0 := by
  have c0 : curT (fun _ : Fin 1 => 0) (fun _ => 1) 2 Bx 0 0 = 1 := rfl
  have c1 : curT (fun _ : Fin 1 => 0) (fun _ => 1) 2 Bx 0 1 = 1 := by
    rw [curT_succ (by norm_num), c0, canon1]; rfl
  have c2 : curT (fun _ : Fin 1 => 0) (fun _ => 1) 2 Bx 0 2 = 0 := by
    rw [curT_succ (by norm_num), c1, canon2]; rfl
  have c3 : curT (fun _ : Fin 1 => 0) (fun _ => 1) 2 Bx 0 3 = 0 := by
    rw [curT_succ (by norm_num), c2]; simp
  have : (Finset.Ico 0 4).filter (fun x => curT (fun _ : Fin 1 => 0) (fun _ => 1) 2 Bx 0 x = 1) = {0, 1} := by
    ext x; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨-, h1⟩, h2⟩
      interval_cases x <;> simp_all
    · rintro (rfl | rfl) <;> simp [c0, c1]
  rw [this]; simp [Bx]

/-- Negative control: before its entry a copy is counted in its entry thread for arbitrarily long, so the
hypothesis `E c ≤ a` is needed. -/
theorem before_entry :
    ((Finset.Ico 0 10).filter fun x => curT (fun _ : Fin 1 => 10) (fun _ => 1) 2 Bx 0 x = 1).card = 10 := by
  rw [Finset.filter_true_of_mem fun x hx => curT_of_le (by simp at hx; omega)]
  simp

end Pool.P0171.Tests
