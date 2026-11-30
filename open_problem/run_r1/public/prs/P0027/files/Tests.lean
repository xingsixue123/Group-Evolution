import Pool.P0027.Probe
import Pool.P0015.Tests

/-!
# Tests for `PlayBlind` and the probe machine (positive and negative controls)
-/

namespace Pool.P0027

open Pool.P0001 Pool.P0015

/-- Positive control: a constant one-query machine is play-blind. -/
example {n : ℕ} (i : Fin n) (Q : Fin 1 → Fin n) : PlayBlind (constQ i Q) :=
  fun _ _ _ _ _ _ => rfl

/-- A one-query machine that remembers the played arm's loss bit. -/
noncomputable abbrev rememberPlayed {n : ℕ} (i : Fin n) (Q : Fin 1 → Fin n) : QMachine n 1 where
  State := Bool
  init := PMF.pure false
  act _ _ := PMF.pure (i, Q)
  next _ _ _ o := PMF.pure o.1

/-- Negative control: a machine that uses the played arm's bit is not play-blind. -/
example {n : ℕ} (i : Fin n) (Q : Fin 1 → Fin n) : ¬ PlayBlind (rememberPlayed i Q) := by
  intro h
  have := h 0 false (i, Q) true false (fun _ => false)
  have h2 := congrArg (fun p : PMF Bool => p true) this
  simp [PMF.pure_apply] at h2

/-- The probe machine pulls the queried arm at the probe position ... -/
example {n B : ℕ} (a : QAct n 1) (u : Fin B) : pull a u u = a.2 0 := by simp [pull]

/-- ... and the played arm elsewhere (negative control). -/
example {n B : ℕ} (a : QAct n 1) (u p : Fin B) (h : p ≠ u) : pull a u p = a.1 := by simp [pull, h]

/-- States of the probe machine for a constant machine on 2 arms with blocks of length 3. -/
example : Fintype.card (probeMachine (by norm_num : 0 < 3) (constQ (0 : Fin 2) ![1])).State = 24 := by
  rw [card_probeMachine]; simp [constQ, Fintype.card_unit]

end Pool.P0027
