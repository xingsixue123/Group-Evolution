import Pool.P0056.WalkI
/-!
# Sanity checks for the walk with inheritance

Two threads (`D = 1`), epoch lengths `2, 1`, horizon `4`.
* `evI`: the thread-`1` copy entering at round `0` is covered only at round `4`, after crossing the
  end (round `2`) of its parent thread-`0` epoch, at a multiple of `B 0 = 2`. It satisfies `HypI`
  (`hypI_x`) but violates P0049's `Hyp` (`not_hyp_x`): an inheritance instance that P0049 cannot express.
* `evBad`: the copy is covered at round `3`. That is not a multiple of `B 0` after crossing, so it
  violates `HypI` (`not_hypI_bad`), as it should.
* The walk of `evI` is computed (`walk_x`). The dyadic corollary's hypotheses hold for this instance.
-/

namespace Pool.P0056.Tests

open Pool.P0056
open Pool.P0049 (Ev walk rise nxt walk_good walk_desc walk_stop)

def Bx (k : ℕ) : ℕ := if k = 0 then 2 else 1

def evI (k a : ℕ) : Option ℕ := if k = 1 ∧ a = 0 then some 4 else none

def evBad (k a : ℕ) : Option ℕ := if k = 1 ∧ a = 0 then some 3 else none

lemma evI_some {k a e : ℕ} (he : evI k a = some e) : k = 1 ∧ a = 0 ∧ e = 4 := by
  unfold evI at he
  split_ifs at he with h1
  · cases he; exact ⟨h1.1, h1.2, rfl⟩

lemma hypI_x : HypI 1 Bx 4 evI where
  pos := by intro j; unfold Bx; split_ifs <;> norm_num
  chain := by intro k; unfold Bx; split_ifs <;> simp_all
  T_dvd := by unfold Bx; norm_num
  ev_ge := by
    intro j a e _ _ _ he; obtain ⟨rfl, rfl, rfl⟩ := evI_some he; simp [Bx]
  ev_dvd := by
    intro j a e _ _ _ he; obtain ⟨rfl, rfl, rfl⟩ := evI_some he; simp [Bx]
  ev_leT := by
    intro j a e _ _ _ he; obtain ⟨rfl, rfl, rfl⟩ := evI_some he; norm_num
  ev_cross := by
    intro j a e i _ _ _ he hij _
    obtain ⟨rfl, rfl, rfl⟩ := evI_some he
    have : i = 0 := by omega
    subst this; simp [Bx]

/-- P0049's `Hyp` excludes this inheritance instance. -/
lemma not_hyp_x : ¬ Pool.P0049.Hyp 1 Bx 4 evI := by
  intro h
  have := h.ev_le 0 0 4 le_rfl (by simp [Bx]) (by norm_num) (by simp [evI])
  simp [Bx] at this

/-- Negative control: a cover at a non-multiple of `B 0` after crossing violates `HypI`. -/
lemma not_hypI_bad : ¬ HypI 1 Bx 4 evBad := by
  intro h
  have := h.ev_cross 1 0 3 0 le_rfl (by simp [Bx]) (by norm_num) (by simp [evBad]) (by norm_num)
    (by simp [nxt, Bx])
  simp [Bx] at this

theorem walk_x : walk 1 Bx 4 evI 0 0 = [Ev.bad 0 0, Ev.good 0 4 1] := by
  rw [walk_desc (by norm_num) (by simp [evI]) (by norm_num)]
  rw [walk_good (e := 4) (by norm_num) (by simp [evI]) (by norm_num), walk_stop (by norm_num)]

example : ((walk 1 Bx 4 evI 0 0).map (Pool.P0049.nb 0)).sum = 1 := by
  rw [walk_x]; simp [Pool.P0049.nb]

/-- The dyadic corollary's halving hypothesis holds for this instance. -/
example : ∀ i < 1, Bx i = 2 * Bx (i+1) := by
  intro i hi; have : i = 0 := by omega
  subst this; simp [Bx]

end Pool.P0056.Tests
