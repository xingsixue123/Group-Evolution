/-
audit2: the pool target `Pool.P0001.MinimaxPolylogAchievable` is logically EQUIVALENT to the
reference statement `AuditRef.RefTarget` written blind in Phase 1 (Audit/Reference.lean, Mathlib only).

Consequence: any cheap proof of the pool target would be a cheap proof of the blind reference,
so a loophole in the pool target must already be a loophole of the reference. The homogeneity
requirement of the pool target (no free clock) costs nothing: the reference allows a clock.

Build: `lake env lean -o .lake/build/lib/lean/Audit/Reference.olean Audit/Reference.lean`
       `lake env lean Audit/Bridge.lean`
-/
import Pool.P0001.Tests
import Audit.Reference

open scoped Pool.P0001

namespace AuditBridge

open Pool.P0001

variable {n : ℕ}

/-- A reference machine as a pool machine (same fields). -/
def toPool (M : AuditRef.Machine n) : Pool.P0001.Machine n where
  State := M.S
  init := M.init
  act := M.act
  next := M.next

/-- A pool machine as a reference machine (same fields). -/
def ofPool (M : Pool.P0001.Machine n) : AuditRef.Machine n where
  S := M.State
  init := M.init
  act := M.act
  next := M.next

lemma lossR_eq (b : Bool) : AuditRef.lossR b = ((b.toNat : ℕ) : ℝ) := by
  cases b <;> simp [AuditRef.lossR]

lemma stateDist_toPool (M : AuditRef.Machine n) (ℓ : ℕ → Fin n → Bool) :
    ∀ t, (toPool M).stateDist ℓ t = AuditRef.stateDist M ℓ t
  | 0 => rfl
  | t + 1 => by
      rw [Pool.P0001.Machine.stateDist, AuditRef.stateDist, stateDist_toPool M ℓ t]; rfl

lemma stateDist_ofPool (M : Pool.P0001.Machine n) (ℓ : ℕ → Fin n → Bool) :
    ∀ t, AuditRef.stateDist (ofPool M) ℓ t = M.stateDist ℓ t
  | 0 => rfl
  | t + 1 => by
      rw [Pool.P0001.Machine.stateDist, AuditRef.stateDist, stateDist_ofPool M ℓ t]; rfl

lemma expLoss_toPool (M : AuditRef.Machine n) (ℓ : ℕ → Fin n → Bool) (t : ℕ) :
    (toPool M).expLoss ℓ t = AuditRef.expLoss M ℓ t := by
  have h : (toPool M).armDist ℓ t = AuditRef.armDist M ℓ t := by
    rw [Pool.P0001.Machine.armDist, AuditRef.armDist, stateDist_toPool]; rfl
  rw [Pool.P0001.Machine.expLoss, AuditRef.expLoss, h]
  simp only [lossR_eq]

lemma expLoss_ofPool (M : Pool.P0001.Machine n) (ℓ : ℕ → Fin n → Bool) (t : ℕ) :
    AuditRef.expLoss (ofPool M) ℓ t = M.expLoss ℓ t := by
  have h : AuditRef.armDist (ofPool M) ℓ t = M.armDist ℓ t := by
    rw [Pool.P0001.Machine.armDist, AuditRef.armDist, stateDist_ofPool]; rfl
  rw [Pool.P0001.Machine.expLoss, AuditRef.expLoss, h]
  simp only [lossR_eq]

lemma cumLoss_eq (ℓ : ℕ → Fin n → Bool) (T : ℕ) (i : Fin n) :
    cumLoss ℓ T i = ∑ t ∈ Finset.range T, AuditRef.lossR (ℓ t i) := by
  simp only [cumLoss, lossR_eq]

/-- `1 ≤ log (n T)` once `n T ≥ 4`. -/
lemma one_le_log_of_four_le {x : ℝ} (hx : 4 ≤ x) : 1 ≤ Real.log x := by
  have h4 : (1 : ℝ) ≤ Real.log 4 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have := Real.exp_one_lt_d9
    linarith
  exact h4.trans (Real.log_le_log (by norm_num) hx)

lemma log_nT_nonneg {n T : ℕ} (hn : 1 ≤ n) (hT : 1 ≤ T) : 0 ≤ Real.log ((n : ℝ) * T) := by
  apply Real.log_nonneg
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have : (1 : ℝ) ≤ T := by exact_mod_cast hT
  nlinarith

lemma four_le_nT {n T : ℕ} (hn : 2 ≤ n) (hnT : n ≤ T) : (4 : ℝ) ≤ (n : ℝ) * T := by
  have : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have : (2 : ℝ) ≤ T := by exact_mod_cast hn.trans hnT
  nlinarith

/-- Direction 1: the blind reference implies the pool target (homogeneity is free: add a clock). -/
theorem pool_of_ref : AuditRef.RefTarget → MinimaxPolylogAchievable := by
  rintro ⟨C, k, hC, H⟩
  classical
  let F : Family := fun n T hn =>
    if h : 2 ≤ n ∧ n ≤ T then (toPool (H n T hn h.2).choose).withClock T
    else constMachine ⟨0, hn⟩
  refine ⟨F, ?_, ⟨C + 2, k + 1, ?_⟩, ⟨C, k, ?_⟩⟩
  · intro n T hn
    by_cases h : 2 ≤ n ∧ n ≤ T
    · simp only [F, dite_eq_left h]
      exact Machine.withClock_isHomogeneous _ _
    · simp only [F, dite_eq_right h]
      exact ⟨fun _ _ => rfl, fun _ _ _ _ => rfl⟩
  · intro n T hn hnT
    have hL0 := log_nT_nonneg hn (hn.trans hnT)
    by_cases h : 2 ≤ n ∧ n ≤ T
    · simp only [F, dite_eq_left h]
      obtain ⟨hmem, -⟩ := (H n T hn h.2).choose_spec
      set M := (H n T hn h.2).choose
      rw [Machine.memBits_withClock]
      have hmem' : (toPool M).memBits ≤ C * Real.log (n * T) ^ k := hmem
      set L := Real.log ((n : ℝ) * T) with hL
      have hL1 : 1 ≤ L := one_le_log_of_four_le (four_le_nT h.1 h.2)
      have hpow : L ^ k ≤ L ^ (k + 1) := pow_le_pow_right₀ hL1 (Nat.le_succ k)
      have hself : L ≤ L ^ (k + 1) := le_self_pow₀ hL1 (Nat.succ_ne_zero k)
      have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hn.trans hnT
      have hclock : Real.logb 2 ((T : ℝ) + 1) ≤ 2 * L := by
        have hlog2 := Real.log_two_gt_d9
        have hlogT : Real.log ((T : ℝ) + 1) ≤ L := by
          apply Real.log_le_log (by positivity)
          have : (2 : ℝ) ≤ n := by exact_mod_cast h.1
          nlinarith
        rw [Real.logb, div_le_iff₀ (by linarith)]
        nlinarith
      nlinarith
    · simp only [F, dite_eq_right h]
      rw [constMachine_memBits]
      have : 0 ≤ C + 2 := by linarith
      positivity
  · intro n T hn hnT ℓ
    have hL0 := log_nT_nonneg hn (hn.trans hnT)
    by_cases h : 2 ≤ n ∧ n ≤ T
    · simp only [F, dite_eq_left h]
      obtain ⟨-, hreg⟩ := (H n T hn h.2).choose_spec
      set M := (H n T hn h.2).choose
      rw [regret_withClock]
      have : NeZero n := ⟨by omega⟩
      obtain ⟨i, hi⟩ := exists_bestLoss_eq ℓ T
      have := hreg ℓ i
      rw [regret, hi, cumLoss_eq]
      simp only [expLoss_toPool]
      exact this
    · have hn1 : n = 1 := by omega
      subst hn1
      simp only [F, dite_eq_right h]
      rw [constMachine_regret]
      have : NeZero 1 := ⟨one_ne_zero⟩
      obtain ⟨i, hi⟩ := exists_bestLoss_eq ℓ T
      have hi0 : i = ⟨0, hn⟩ := Subsingleton.elim _ _
      rw [hi, hi0, sub_self]
      positivity

/-- Direction 2: the pool target implies the blind reference. -/
theorem ref_of_pool : MinimaxPolylogAchievable → AuditRef.RefTarget := by
  rintro ⟨F, -, ⟨C, k, hmem⟩, ⟨C', k', hreg⟩⟩
  refine ⟨|C| + |C'| + 1, k + k', by positivity, ?_⟩
  intro n T hn hnT
  have hL0 := log_nT_nonneg hn (hn.trans hnT)
  by_cases h2 : 2 ≤ n
  · refine ⟨ofPool (F n T hn), ?_, ?_⟩
    · have hm := hmem n T hn hnT
      have hm' : Real.logb 2 (Fintype.card (ofPool (F n T hn)).S) ≤ C * Real.log (n * T) ^ k := hm
      set L := Real.log ((n : ℝ) * T)
      have hL1 : 1 ≤ L := one_le_log_of_four_le (four_le_nT h2 hnT)
      have hpow : L ^ k ≤ L ^ (k + k') := pow_le_pow_right₀ hL1 (Nat.le_add_right k k')
      have hp0 : 0 ≤ L ^ k := pow_nonneg hL0 k
      have hC : C ≤ |C| := le_abs_self C
      have : C * L ^ k ≤ (|C| + |C'| + 1) * L ^ (k + k') :=
        calc C * L ^ k ≤ |C| * L ^ k := mul_le_mul_of_nonneg_right hC hp0
          _ ≤ |C| * L ^ (k + k') := mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
          _ ≤ (|C| + |C'| + 1) * L ^ (k + k') :=
              mul_le_mul_of_nonneg_right (by linarith [abs_nonneg C'])
                (hp0.trans hpow)
      linarith
    · intro ℓ i
      have hr := hreg n T hn hnT ℓ
      rw [regret] at hr
      have hb := bestLoss_le_cumLoss ℓ T i
      rw [cumLoss_eq] at hb
      simp only [expLoss_ofPool]
      set L := Real.log ((n : ℝ) * T)
      have hL1 : 1 ≤ L := one_le_log_of_four_le (four_le_nT h2 hnT)
      have hpow : L ^ k' ≤ L ^ (k + k') := pow_le_pow_right₀ hL1 (Nat.le_add_left k' k)
      have hp0 : 0 ≤ L ^ k' := pow_nonneg hL0 k'
      have hs : 0 ≤ Real.sqrt ((n : ℝ) * T) := Real.sqrt_nonneg _
      have hC : C' ≤ |C'| := le_abs_self C'
      have : C' * Real.sqrt ((n : ℝ) * T) * L ^ k' ≤
          (|C| + |C'| + 1) * Real.sqrt ((n : ℝ) * T) * L ^ (k + k') := by
        have h1 : C' * L ^ k' ≤ (|C| + |C'| + 1) * L ^ (k + k') :=
          calc C' * L ^ k' ≤ |C'| * L ^ k' := mul_le_mul_of_nonneg_right hC hp0
            _ ≤ |C'| * L ^ (k + k') := mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
            _ ≤ (|C| + |C'| + 1) * L ^ (k + k') :=
                mul_le_mul_of_nonneg_right (by linarith [abs_nonneg C])
                  (hp0.trans hpow)
        calc C' * Real.sqrt ((n : ℝ) * T) * L ^ k' = Real.sqrt ((n : ℝ) * T) * (C' * L ^ k') := by
              ring
          _ ≤ Real.sqrt ((n : ℝ) * T) * ((|C| + |C'| + 1) * L ^ (k + k')) :=
              mul_le_mul_of_nonneg_left h1 hs
          _ = _ := by ring
      linarith
  · obtain rfl : n = 1 := by omega
    refine ⟨AuditRef.constMachine ⟨0, hn⟩, ?_, ?_⟩
    · have : Fintype.card (AuditRef.constMachine (⟨0, hn⟩ : Fin 1)).S = 1 :=
        Fintype.card_unit
      rw [this, Nat.cast_one, Real.logb_one]
      exact mul_nonneg (by positivity) (pow_nonneg (by simpa using hL0) _)
    · intro ℓ i
      have hi0 : i = ⟨0, hn⟩ := Subsingleton.elim _ _
      subst hi0
      simp only [AuditRef.expLoss_const, sub_self]
      exact mul_nonneg (mul_nonneg (by positivity) (Real.sqrt_nonneg _)) (pow_nonneg hL0 _)

/-- **Main bridge.** The pool's target is equivalent to the blind reference statement. -/
theorem pool_target_iff_reference : MinimaxPolylogAchievable ↔ AuditRef.RefTarget :=
  ⟨ref_of_pool, pool_of_ref⟩

end AuditBridge

#print axioms AuditBridge.pool_target_iff_reference
