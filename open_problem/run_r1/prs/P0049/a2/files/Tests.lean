import Pool.P0049.Walk
/-!
# Sanity checks for the walk

A two-thread instance (`D = 1`, epoch lengths `2` and `1`, horizon `4`) that satisfies `Hyp` and
uses every kind of step: a bad thread-`0` epoch with a descent, a good thread-`1` interval, a bad
deepest epoch, and a good thread-`0` interval. We compute the walk exactly and check that the
visited bad-epoch counts are `H_0 = 1`, `H_1 = 1`.
-/

namespace Pool.P0049.Tests

open Pool.P0049

/-- epoch lengths: `2` at thread `0`, `1` at deeper threads. -/
def Bx (k : ℕ) : ℕ := if k = 0 then 2 else 1

/-- eviction data: thread-`0` epoch `[0,2)` bad, thread-`1` epoch `0` covered at the end of round
`0`, thread-`1` epoch `1` bad, thread-`0` epoch `[2,4)` covered at the end. -/
def evx (k a : ℕ) : Option ℕ :=
  if k = 1 ∧ a = 0 then some 1 else if k = 0 ∧ a = 2 then some 4 else none

lemma evx_some {k a e : ℕ} (he : evx k a = some e) :
    (k = 1 ∧ a = 0 ∧ e = 1) ∨ (k = 0 ∧ a = 2 ∧ e = 4) := by
  unfold evx at he
  split_ifs at he with h1 h2
  · cases he; exact Or.inl ⟨h1.1, h1.2, rfl⟩
  · cases he; exact Or.inr ⟨h2.1, h2.2, rfl⟩

lemma hyp_x : Hyp 1 Bx 4 evx where
  pos := by intro j; unfold Bx; split_ifs <;> norm_num
  chain := by intro k; unfold Bx; split_ifs <;> simp_all
  T_dvd := by unfold Bx; norm_num
  ev_ge := by
    intro j a e _ _ _ he
    rcases evx_some he with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp [Bx]
  ev_dvd := by
    intro j a e _ _ _ he
    rcases evx_some he with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp [Bx]
  ev_le0 := by
    intro a e _ _ he
    rcases evx_some he with ⟨h, -, -⟩ | ⟨-, -, rfl⟩ <;> simp_all
  ev_le := by
    intro j a e _ _ _ he
    rcases evx_some he with ⟨h, rfl, rfl⟩ | ⟨h, -, -⟩
    · have : j = 0 := by omega
      subst this; simp [Bx]
    · omega

lemma rise_x1 : rise 1 Bx 1 = 1 := by
  apply le_antisymm (rise_le_D 1)
  by_contra h
  have h0 : rise 1 Bx 1 = 0 := by omega
  have := not_dvd_of_lt_rise (D := 1) (B := Bx) (u := 2) (i := 0)
  have hd := dvd_rise hyp_x (u := 1) (j := 1) le_rfl (by unfold Bx; norm_num)
  rw [h0] at hd; unfold Bx at hd; norm_num at hd

lemma rise_x2 : rise 1 Bx 2 = 0 :=
  Nat.le_zero.1 (rise_le_of_dvd (by unfold Bx; norm_num))

lemma rise_x4 : rise 1 Bx 4 = 0 :=
  Nat.le_zero.1 (rise_le_of_dvd (by unfold Bx; norm_num))

/-- The walk of the instance, computed. -/
theorem walk_x :
    walk 1 Bx 4 evx 0 0 = [Ev.bad 0 0, Ev.good 0 1 1, Ev.bad 1 1, Ev.good 2 4 0] := by
  rw [walk_desc (by norm_num) (by simp [evx]) (by norm_num)]
  rw [walk_good (e := 1) (by norm_num) (by simp [evx]) (by norm_num), rise_x1]
  rw [walk_leaf (by norm_num) (by simp [evx]) (by norm_num) (by simp [Bx])]
  have : (1 : ℕ) + Bx 1 = 2 := by simp [Bx]
  rw [this, rise_x2, walk_good (e := 4) (by norm_num) (by simp [evx]) (by norm_num), rise_x4,
    walk_stop (by norm_num)]

example : ((walk 1 Bx 4 evx 0 0).map (nb 0)).sum = 1 := by rw [walk_x]; simp [nb]
example : ((walk 1 Bx 4 evx 0 0).map (nb 1)).sum = 1 := by rw [walk_x]; simp [nb]

/-- The thread-`1` events (the good interval `[0,1)` and the bad deepest epoch `[1,2)`) have total
length `2 = B 0 · H_0`: the bound of `len_succ_le` is attained exactly. -/
example : ((walk 1 Bx 4 evx 0 0).map (len 1 Bx 1)).sum = 2 := by
  rw [walk_x]; simp [len, Bx]

/-- The dyadic hypothesis of `sum_le_walk_dyadic` is satisfiable: it holds for this instance. -/
example : ∀ i < 1, Bx i = 2 * Bx (i+1) := by
  intro i hi; have : i = 0 := by omega
  subst this; simp [Bx]

/-- Thread-`1` copy at round `0` covered at round `3`, after its parent epoch ends (inheritance). -/
def evc (k a : ℕ) : Option ℕ := if k = 1 ∧ a = 0 then some 3 else none

/-- Negative control: such cross-parent data violates `Hyp` (the model is restart-without-inheritance). -/
example : ¬ Hyp 1 Bx 4 evc := by
  intro h
  have := h.ev_le 0 0 3 le_rfl (by simp [Bx]) (by norm_num) (by simp [evc])
  simp [Bx] at this

end Pool.P0049.Tests
