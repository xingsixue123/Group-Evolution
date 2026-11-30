-- evidence: same Ev.dyadicVacuous Pool.P0049.sum_le_walk_dyadic
import Pool.P0049.Walk

theorem Ev.dyadicVacuous : type_of% @Pool.P0049.sum_le_walk_dyadic := by
  intro D B T ev h hdy
  exfalso
  have key : ∀ k, B 0 = 2 ^ k * B k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [ih, hdy k, pow_succ]; ring
  have h1 := key (B 0)
  have hp := h.pos (B 0)
  have h2 : B 0 < 2 ^ (B 0) := Nat.lt_two_pow_self
  have h3 : 2 ^ (B 0) ≤ 2 ^ (B 0) * B (B 0) := Nat.le_mul_of_pos_right _ hp
  omega
