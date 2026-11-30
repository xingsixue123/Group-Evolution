import Pool.P0216.BConc
import Pool.P0203.Tests

/-! Tests for P0216 on P0194's test instance (`wB = 1/4`, `cB = 4`). -/

open Finset Pool.P0001 Pool.P0050 Pool.P0194 Pool.P0194.Tests Pool.P0203

namespace Pool.P0216.Tests

/-- The instance satisfies `cB·wB = 1`, hence `cB ≥ 1`. -/
theorem cB_ge_one_par : 1 ≤ par.cB := (cB_ge_one par par_intended.1 par_intended.2.1).1

open Classical in
/-- **Joint satisfiability only**: `prob_not_goodB` instantiates on P0194's test instance at `L = 1`. At `L = 1` the
right-hand side `2(T+1)²e^{−1}` is `≥ 1`, so this instance says nothing about probabilities; see `goodB_large`. -/
theorem goodB_instance (ℓ : LossSeq 2) (rc0 : RC par) (T : ℕ) :
    (∑ ω : Fin T → RC par, Pool.P0092.wgt (nuD par par_intended.1 (by decide)) ω *
      if Pool.P0158.GoodV (DB par ℓ rc0) (fun _ _ => true) (fun _ => par.cB)
        (Pool.P0158.rmax1 (fun _ => par.cB)) 1 T ω
      then (0 : ℝ) else 1) ≤ 2 * ((T : ℝ) + 1) ^ 2 * Real.exp (-1) :=
  prob_not_goodB par ℓ rc0 par_intended.1 (by decide) par_intended.2.1 one_pos T

/-- `2(T+1)²e^{−(2·log(T+1)+5)} = 2e^{−5}`. -/
theorem bound_large (T : ℕ) :
    2 * ((T : ℝ) + 1) ^ 2 * Real.exp (-(2 * Real.log ((T : ℝ) + 1) + 5)) = 2 * Real.exp (-5) := by
  have hx : (0 : ℝ) < (T : ℝ) + 1 := by positivity
  have e : Real.exp (-(2 * Real.log ((T : ℝ) + 1) + 5)) = Real.exp (-5) / ((T : ℝ) + 1) ^ 2 := by
    rw [show -(2 * Real.log ((T : ℝ) + 1) + 5) = -5 - (2 : ℕ) * Real.log ((T : ℝ) + 1) by push_cast; ring,
      Real.exp_sub, Real.exp_nat_mul, Real.exp_log hx]
  rw [e]; field_simp

theorem two_exp_neg_five_lt_one : 2 * Real.exp (-5) < 1 := by
  have h : (6 : ℝ) ≤ Real.exp 5 := by linarith [Real.add_one_le_exp (5 : ℝ)]
  rw [Real.exp_neg]
  have hp : 0 < Real.exp 5 := Real.exp_pos 5
  rw [mul_inv_lt_iff₀ hp]; linarith

open Classical in
/-- **Informative instance**: at `L = 2·log(T+1) + 5` the good event of `prob_not_goodB` fails with probability
`≤ 2e^{−5} < 1`, for every horizon `T`, on P0194's test instance. -/
theorem goodB_large (ℓ : LossSeq 2) (rc0 : RC par) (T : ℕ) :
    (∑ ω : Fin T → RC par, Pool.P0092.wgt (nuD par par_intended.1 (by decide)) ω *
      if Pool.P0158.GoodV (DB par ℓ rc0) (fun _ _ => true) (fun _ => par.cB)
        (Pool.P0158.rmax1 (fun _ => par.cB)) (2 * Real.log ((T : ℝ) + 1) + 5) T ω
      then (0 : ℝ) else 1) < 1 := by
  have hL : 0 < 2 * Real.log ((T : ℝ) + 1) + 5 := by
    have : 0 ≤ Real.log ((T : ℝ) + 1) := Real.log_nonneg (by linarith [(Nat.cast_nonneg T : (0 : ℝ) ≤ T)])
    linarith
  have h := prob_not_goodB par ℓ rc0 par_intended.1 (by decide) par_intended.2.1 hL T
  rw [bound_large] at h
  exact lt_of_le_of_lt h two_exp_neg_five_lt_one

/-- The test instance with `cB = 1` (so `cB·wB = 1/4 ≠ 1`); the round-kind law is unchanged. -/
noncomputable abbrev par1 : ParD 2 (Fin 1) := { par with cB := 1 }

theorem par1_law : par1.IsLaw := par_intended.1

/-- The hypothesis `cB·wB = 1` fails on `par1`. -/
theorem hcw_fails : par1.cB * par1.wB ≠ 1 := by norm_num

/-- **Negative control (the bias is real).** On `par1`, with every loss equal to `1` (so `bPol = 1`), the conditional
mean of the `B̂` increment minus `bPol` is `−3/4` at every round and history: `B̂` is biased. -/
theorem bias_par1 (rc0 : RC par1) {u : ℕ} (ω : Fin u → RC par1) :
    ∑ z : RC par1, wR par1 z * DB par1 (fun _ _ => true) rc0 u (Fin.snoc ω z) = -3 / 4 := by
  rw [mean_DB par1 (fun _ _ => true) rc0 par1_law (by decide) ω]
  have hb : bPol par1 (fun _ _ => true) (extD par1 rc0 ω) u = 1 := by
    unfold bPol; simp
  rw [hb]; norm_num

/-- …hence P0158's `IncrV` (mean-zero field) fails for `B̂`'s increments on `par1`, for every range and variance. -/
theorem not_incrV_par1 (rc0 : RC par1) (r v : ℕ → ℝ) :
    ¬ Pool.P0158.IncrV (nuD par1 par1_law (by decide)) (DB par1 (fun _ _ => true) rc0) r v := by
  intro h
  have hm := h.mean 0 (Fin.elim0 : Fin 0 → RC par1)
  simp only [nuD_toReal] at hm
  rw [bias_par1 rc0] at hm
  norm_num at hm

/-- `goodB_run` instantiated on the test instance: on the good event of a full coin sequence, every interval sum of
`B̂` increments minus `bPol` is within the width. -/
theorem goodB_run_par (ℓ : LossSeq 2) (rc0 : RC par) (ω : ℕ → RC par) (T : ℕ)
    (hgood : Pool.P0158.GoodV (DB par ℓ rc0) (fun _ _ => true) (fun _ => par.cB)
      (Pool.P0158.rmax1 (fun _ => par.cB)) 1 T (pre par ω T)) :
    |∑ u ∈ Ico 0 T, (incBD par ℓ ω u - bPol par ℓ ω u)| <
      Pool.P0158.widV (∑ _s ∈ Ico 0 T, par.cB) (Pool.P0158.rmax1 (fun _ => par.cB) 0 T) 1 :=
  goodB_run par ℓ rc0 ω T hgood 0 T (Nat.zero_le _) le_rfl

end Pool.P0216.Tests
