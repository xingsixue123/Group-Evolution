import Pool.P0096.State

/-!
# Tests for the finite-data sleeping Hedge

* `st_two` (computed value): one specialist awake at rounds `0, 1` with losses `1, 1` has loss data `2`.
* `pw_eq_instance`, `abs_ρM_instance`: the main theorems on a concrete instance (two specialists).
* `rewake_breaks` (negative control): if a specialist is awake at round `0` (loss `1`), asleep at round
  `1` and awake again at round `2`, the true integer state at round `2` has loss data `1`, while `stepR`
  restarts it at `(0, 0)`. So `stR_succ` fails without `NoRewake`: the hypothesis is needed.
-/

namespace Pool.P0096.Tests

open Pool.P0096

lemma st_two (q : Fin 1 → ℝ) (η δ : ℝ) :
    (st q η δ (fun _ _ => true) (fun _ _ => 1) 2 0).1 = 2 := by
  simp [st]

/-- Two specialists: specialist `i` awake from round `i` on. -/
def aw2 : ℕ → Fin 2 → Bool := fun s i => decide (i.val ≤ s)
/-- Integer losses. -/
def b2 : ℕ → Fin 2 → ℕ := fun s j => s % 2 + j.val

lemma pw_eq_instance (η δ : ℝ) (t : ℕ) :
    Pool.P0089.pw (fun _ : Fin 2 => (1 : ℝ)) η aw2 (fun s j => (b2 s j : ℝ)) (ρM (fun _ => 1) η δ aw2 b2) t =
      wOf (fun _ => 1) η δ (st (fun _ => 1) η δ aw2 b2 t) :=
  pw_eq_wOf (fun _ => one_pos) t

lemma abs_ρM_instance (η : ℝ) (t : ℕ) :
    |ρM (fun _ : Fin 2 => (1 : ℝ)) η (1 / 10) aw2 b2 t| ≤ 1 / 10 / 2 :=
  abs_ρM_le (by norm_num) t

/-- Awake at `0`, asleep at `1`, awake at `2`. -/
def awR : ℕ → Fin 1 → Bool := fun s _ => decide (s ≠ 1)

lemma not_noRewake : ¬ NoRewake awR := by
  intro h
  have := h (0 : Fin 1) 0 1 (by norm_num) (by decide) (by decide) 2 (by norm_num)
  simp [awR] at this

lemma rewake_breaks (q : Fin 1 → ℝ) (η δ : ℝ) :
    stR q η δ awR (fun _ _ => 1) 2 ≠ stepR q η δ (stR q η δ awR (fun _ _ => 1) 1) (awR 1) (awR 2)
      (fun _ => 1) := by
  intro h
  have h0 := congrFun h 0
  have hst : (st q η δ awR (fun _ _ => 1) 2 0).1 = 1 := by simp [st, awR]
  simp only [stR, stepR, awR] at h0
  simp only [show decide ((2 : ℕ) ≠ 1) = true from rfl, show decide ((1 : ℕ) ≠ 1) = false from rfl,
    if_true, Bool.false_eq_true, if_false, Option.some.injEq] at h0
  rw [h0] at hst
  simp at hst

end Pool.P0096.Tests
