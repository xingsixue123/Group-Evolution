import Pool.P0039.Freedman

/-!
# Tests for the Freedman-type bound

* `freedman_nonvacuous`: the hypotheses are satisfiable by a machine with genuine randomness. The machine is a one-step
  random walk on states `{0, +1, -1}` (`Fin 3`, values `0, 1, -1`). From `0` it moves to `±1` with a fair coin, and
  `±1` are absorbing. `Z t s` is the value, so the increments have conditional mean `0` and can be **positive** (`+1`).
  The variance bound is `v = 1`, `V t = t`, `κ = 1/2`, `c = 0`.
-/

open Real Finset Pool.P0001 Pool.P0012 Pool.P0023

namespace Pool.P0039

/-- A fair coin between the states `1` and `2` of `Fin 3`. -/
noncomputable def coin12 : PMF (Fin 3) :=
  PMF.ofFintype (fun i => if i = 0 then 0 else 2⁻¹) (by
    simp [Fin.sum_univ_three, ENNReal.inv_two_add_inv_two])

/-- One arm; a one-step random walk from `0` to `±1`. -/
noncomputable def walkMachine : Machine 1 where
  State := Fin 3
  init := PMF.pure 0
  act _ _ := PMF.pure 0
  next _ s _ _ := if s = 0 then coin12 else PMF.pure s

/-- The state as an element of `Fin 3` (definitional). -/
def toFin (s : walkMachine.State) : Fin 3 := s

/-- An element of `Fin 3` as a state (definitional). -/
def ofFin (i : Fin 3) : walkMachine.State := i

/-- Values `0 ↦ 0`, `1 ↦ 1`, `2 ↦ -1`. -/
def val (i : Fin 3) : ℝ := if i = 1 then 1 else if i = 2 then -1 else 0

/-- The process: the value of the state. -/
def Zw (_ : ℕ) (s : walkMachine.State) : ℝ := val (toFin s)

lemma coin12_toReal (i : Fin 3) : (coin12 i).toReal = if i = 0 then 0 else 1 / 2 := by
  unfold coin12; split_ifs with h <;> simp [h]

lemma stepExp_walk (ℓ : LossSeq 1) (t : ℕ) (s : walkMachine.State) (f : walkMachine.State → ℝ) :
    stepExp walkMachine ℓ t s f =
      if toFin s = 0 then (f (ofFin 1) + f (ofFin 2)) / 2 else f s := by
  change ∑ a : Fin 1, (PMF.pure (0 : Fin 1) a).toReal *
      ∑ s' : Fin 3, ((if toFin s = 0 then coin12 else PMF.pure (toFin s)) s').toReal * f (ofFin s') = _
  simp only [Fin.sum_univ_one, PMF.pure_apply, if_true, ENNReal.toReal_one, one_mul]
  split_ifs with h
  · simp only [Fin.sum_univ_three, coin12_toReal]; norm_num; ring
  · rw [Finset.sum_eq_single (toFin s)]
    · simp; rfl
    · intro b _ hb; simp [PMF.pure_apply, hb]
    · simp

lemma toFin_ofFin (i : Fin 3) : toFin (ofFin i) = i := rfl

lemma init_ne_zero (s : walkMachine.State) (hs : walkMachine.init s ≠ 0) : toFin s = 0 := by
  by_contra h
  apply hs
  change (PMF.pure (0 : Fin 3)) (toFin s) = 0
  rw [PMF.pure_apply, if_neg h]

lemma next_support (t : ℕ) (s s' : walkMachine.State) (a : Fin 1) (b : Bool)
    (h : walkMachine.next t s a b s' ≠ 0) : (toFin s = 0 ∧ toFin s' ≠ 0) ∨ (toFin s ≠ 0 ∧ s' = s) := by
  change (if toFin s = 0 then coin12 else PMF.pure (toFin s)) (toFin s') ≠ 0 at h
  by_cases hs : toFin s = 0
  · left; refine ⟨hs, fun h' => h ?_⟩
    rw [if_pos hs]; unfold coin12; simp [h']
  · right; refine ⟨hs, ?_⟩
    rw [if_neg hs, PMF.pure_apply] at h
    by_contra hne; exact h (if_neg (fun e => hne e))

lemma val_cases (i : Fin 3) : (i = 0 ∧ val i = 0) ∨ (i = 1 ∧ val i = 1) ∨ (i = 2 ∧ val i = -1) := by
  fin_cases i <;> simp [val]

lemma freedman_nonvacuous (ℓ : LossSeq 1) (T : ℕ) (x : ℝ) :
    probGe walkMachine ℓ T (fun s => Zw T s - (1 / 2) * (T : ℝ)) (0 + x / (1 / 2)) ≤ exp (-x) := by
  refine freedman walkMachine ℓ Zw (fun t _ => (t : ℝ)) (fun _ _ => 1) 0 (1 / 2) x (by norm_num)
    ?_ ?_ ?_ ?_ ?_
  · intro s hs
    have h0 := init_ne_zero s hs
    simp [Zw, h0, val]
  · intro t _ s _ a s' _ hn
    rcases next_support t s s' a _ hn with ⟨h1, _⟩ | ⟨_, h2⟩
    · simp only [Zw, h1, val]
      rcases val_cases (toFin s') with ⟨h, hv⟩ | ⟨h, hv⟩ | ⟨h, hv⟩ <;> simp_all <;> norm_num
    · subst h2; simp [Zw]
  · intro t _ s _ a s' _ _
    push_cast; linarith
  · intro t _ s _
    rw [stepExp_walk ℓ t s]
    split_ifs with h
    · simp [Zw, toFin_ofFin, val, h]
    · simp [Zw]
  · intro t _ s _
    rw [stepExp_walk ℓ t s]
    split_ifs with h
    · simp [Zw, toFin_ofFin, val, h]
    · simp [Zw]

end Pool.P0039
