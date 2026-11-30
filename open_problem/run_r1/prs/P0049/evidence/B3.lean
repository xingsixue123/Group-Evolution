-- evidence: same Ev.dyadic_vacuous Pool.P0049.sum_le_walk_dyadic
import Pool.P0049.Walk

/-- `sum_le_walk_dyadic` holds vacuously: `Hyp.pos` (`0 < B j` for all `j`) together with
`B i = 2 * B (i+1)` for all `i` is impossible, since then `B 0 = 2^m * B m ≥ 2^m` for every `m`. -/
theorem Ev.dyadic_vacuous : type_of% @Pool.P0049.sum_le_walk_dyadic := by
  intro D B T ev h hdy
  exfalso
  have key : ∀ m, B 0 = 2 ^ m * B m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [ih, hdy m, pow_succ]; ring
  have h1 := key (B 0)
  have hpos := h.pos (B 0)
  have hlt : B 0 < 2 ^ (B 0) := Nat.lt_two_pow_self
  have : 2 ^ (B 0) ≤ 2 ^ (B 0) * B (B 0) := Nat.le_mul_of_pos_right _ hpos
  omega
