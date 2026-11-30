import Pool.P0294.Statement
import Pool.P0044.Minimax
import Pool.P0106.MemThreshold

/-!
# Audit probe (tasks 4, 5, 6): explicit constants of `Pool.P0294.main`, the range where its regret bound is
vacuous, a point where it is not, and consistency with the merged lower bounds

* `hstep`: the chain P0294.goodBound → P0292.famHyp → P0278.stepAtIn gives P0173's `StepAtIn CoinCls cc 30`
  with `cc = max (CF (10¹⁷·5³⁰)) 0 + 6`.
* `main_explicit`: re-running P0173's `minimax_of_StepAtIn` proof with these values gives `main`'s constants:
  memory `C = 2·c₁·2³⁰`, `k = 31`; regret `C' = 12·c₁²·4³⁰`, `k' = 60`, `c₁ = max cc 1`.
* `c₁_eq`: `c₁ = 93318607807445526361465454101562500012` (about `9.3·10³⁷`).
* `regret_target_vacuous`: for `1 ≤ n ≤ T`, `nT ≥ 3` and `T ≤ 10¹⁹⁰`, the regret bound is `≥ T`, so it is
  implied by `regret ≤ T` (P0001's `regret_le`): vacuous there.
* `regret_target_nontrivial`: at `n = 2`, `T = 10⁷⁰⁰` the regret bound is `< T / 2`.
* Cross-direction: `cross_P0044`, `cross_P0106`, `cross_main`, `explicit_consistent`, `no_polylogPenalty`.
* Degenerate witness: `main_family_one_one` (one state at `n = T = 1`), `main_family_needs_states`.
-/

open scoped ENNReal Pool.P0001
open Pool.P0001 Pool.P0161 Pool.P0173 Real

namespace Audit.Explicit

noncomputable def Cg : ℝ := 100000000000000000 * 5 ^ 30
noncomputable def cc : ℝ := max (Pool.P0292.CF Cg) 0 + 6

theorem hstep : StepAtIn (fun {n} M => CoinCls (n := n) M) cc 30 :=
  Pool.P0278.stepAtIn (Pool.P0292.famHyp Pool.P0294.goodBound)

/-- P0173's `minimax_of_StepAtIn`, re-run at `hstep` with the constants written out. -/
theorem main_explicit : ∃ F : Family, (∀ n T hn, (F n T hn).IsHomogeneous) ∧
    MemoryBound F (2 * max cc 1 * 2 ^ 30) 31 ∧
    RegretBound F (fun n T => 12 * max cc 1 ^ 2 * 4 ^ 30 * Real.sqrt (n * T) * Real.log (n * T) ^ 60) := by
  classical
  have hzero := coinCls_zero
  let F : Family := fun n T hn =>
    if h : n ≤ T ∧ 2 ≤ n then Classical.choose (exists_machineIn hstep hzero hn T (le_trans hn h.1))
    else triv n hn
  have hspec : ∀ n T (hn : 1 ≤ n) (h : n ≤ T ∧ 2 ≤ n), F n T hn =
      Classical.choose (exists_machineIn hstep hzero hn T (le_trans hn h.1)) := by
    intro n T hn h; simp only [F, dif_pos h]
  have htriv : ∀ n T (hn : 1 ≤ n) (h : ¬ (n ≤ T ∧ 2 ≤ n)), F n T hn = triv n hn := by
    intro n T hn h; simp only [F, dif_neg h]
  set c₁ := max cc 1 with hc₁
  have hc₁1 : 1 ≤ c₁ := le_max_right _ _
  have hLam : ∀ n T, 2 ≤ n → n ≤ T →
      Lam cc 30 n T ≤ c₁ * 2 ^ 30 * Real.log ((n : ℝ) * T) ^ 30 := by
    intro n T h2 hnT
    have hl := one_le_log h2 hnT
    unfold Lam Lg
    rw [mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) 30) (by linarith)
  refine ⟨F, ?_, ?_, ?_⟩
  · intro n T hn
    by_cases h : n ≤ T ∧ 2 ≤ n
    · rw [hspec n T hn h]
      exact (Classical.choose_spec (exists_machineIn hstep hzero hn T (le_trans hn h.1))).2.1
    · rw [htriv n T hn h]; exact triv_isHomogeneous n hn
  · intro n T hn hnT
    have hl0 : 0 ≤ Real.log ((n : ℝ) * T) := Lg_nonneg hn (le_trans hn hnT)
    by_cases h : n ≤ T ∧ 2 ≤ n
    · rw [hspec n T hn h]
      have hm := (Classical.choose_spec (exists_machineIn hstep hzero hn T (le_trans hn h.1))).2.2.1
      have hΛ0 : 0 ≤ Lam cc 30 n T := le_trans zero_le_one (one_le_Lam hn (le_trans hn hnT))
      calc _ ≤ (Nat.log 2 T : ℝ) * Lam cc 30 n T := hm
        _ ≤ (2 * Real.log ((n : ℝ) * T)) * (c₁ * 2 ^ 30 * Real.log ((n : ℝ) * T) ^ 30) :=
            mul_le_mul (natLog_le_two_log hn hnT) (hLam n T h.2 hnT) hΛ0 (by positivity)
        _ = 2 * c₁ * 2 ^ 30 * Real.log ((n : ℝ) * T) ^ 31 := by ring
    · rw [htriv n T hn h, triv_memBits]; positivity
  · intro n T hn hnT ℓ
    have hl0 : 0 ≤ Real.log ((n : ℝ) * T) := Lg_nonneg hn (le_trans hn hnT)
    by_cases h : n ≤ T ∧ 2 ≤ n
    · rw [hspec n T hn h]
      have hr := (Classical.choose_spec (exists_machineIn hstep hzero hn T (le_trans hn h.1))).2.2.2 ℓ
      have hΛ1 := one_le_Lam (c := cc) (k := 30) hn (le_trans hn hnT)
      have hΛ2 : Lam cc 30 n T ^ 2 ≤ c₁ ^ 2 * 4 ^ 30 * Real.log ((n : ℝ) * T) ^ 60 := by
        calc Lam cc 30 n T ^ 2 ≤ (c₁ * 2 ^ 30 * Real.log ((n : ℝ) * T) ^ 30) ^ 2 :=
              pow_le_pow_left₀ (by linarith) (hLam n T h.2 hnT) 2
          _ = c₁ ^ 2 * 4 ^ 30 * Real.log ((n : ℝ) * T) ^ 60 := by ring
      calc _ ≤ 12 * Lam cc 30 n T ^ 2 * Real.sqrt (n * T) := hr
        _ ≤ 12 * (c₁ ^ 2 * 4 ^ 30 * Real.log ((n : ℝ) * T) ^ 60) * Real.sqrt (n * T) := by gcongr
        _ = 12 * c₁ ^ 2 * 4 ^ 30 * Real.sqrt (n * T) * Real.log ((n : ℝ) * T) ^ 60 := by ring
    · have hn1 : n = 1 := by omega
      subst hn1
      rw [regret_one]; positivity

/-! ### The constants -/

theorem cc_eq : cc = 93318607807445526361465454101562500012 := by
  unfold cc Pool.P0292.CF Cg
  rw [max_eq_left (by norm_num : (0 : ℝ) ≤ 100000000000000000 * 5 ^ 30)]
  have h : (0 : ℝ) ≤ 6 + 5000000000000000 * 5 ^ 28 + 100000000000000000 * 5 ^ 30 + 160 * 600001 ^ 2 * 5 ^ 26 := by
    norm_num
  rw [max_eq_left h]
  norm_num

theorem c₁_eq : max cc 1 = 93318607807445526361465454101562500012 := by
  rw [cc_eq]; exact max_eq_left (by norm_num)

/-- The regret constant `C' = 12·c₁²·4³⁰ ≥ 10⁹⁵`. -/
theorem Creg_ge : (10 : ℝ) ^ 95 ≤ 12 * max cc 1 ^ 2 * 4 ^ 30 := by
  rw [c₁_eq]; norm_num

/-- and `C' ≤ 1.3·10⁹⁵`. -/
theorem Creg_le : 12 * max cc 1 ^ 2 * 4 ^ 30 ≤ (13 : ℝ) * 10 ^ 94 := by
  rw [c₁_eq]; norm_num

/-- The regret bound of `main_explicit`. -/
noncomputable def R (n T : ℕ) : ℝ :=
  12 * max cc 1 ^ 2 * 4 ^ 30 * Real.sqrt (n * T) * Real.log (n * T) ^ 60

lemma one_lt_log_three : 1 < Real.log 3 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have := Real.exp_one_lt_d9
  linarith

/-- **Vacuous range.** For `T ≤ 10¹⁹⁰` (and `nT ≥ 3`) the regret bound is at least `T`. -/
theorem regret_target_vacuous (n T : ℕ) (hn : 1 ≤ n) (_hnT : n ≤ T) (h3 : 3 ≤ n * T)
    (hT : (T : ℝ) ≤ 10 ^ 190) : (T : ℝ) ≤ R n T := by
  have hN : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have h3r : (3 : ℝ) ≤ (n : ℝ) * T := by exact_mod_cast h3
  have hL : 1 ≤ Real.log ((n : ℝ) * T) :=
    (one_lt_log_three.trans_le (Real.log_le_log (by norm_num) h3r)).le
  have hL60 : 1 ≤ Real.log ((n : ℝ) * T) ^ 60 := one_le_pow₀ hL
  have hsT : Real.sqrt T ≤ Real.sqrt ((n : ℝ) * T) := Real.sqrt_le_sqrt (by nlinarith)
  have h190 : (T : ℝ) ≤ ((10 : ℝ) ^ 95) ^ 2 := by
    have e : ((10 : ℝ) ^ 95) ^ 2 = 10 ^ 190 := by norm_num
    rw [e]; exact hT
  have hs95 : Real.sqrt T ≤ 10 ^ 95 := by
    calc Real.sqrt T ≤ Real.sqrt ((10 ^ 95 : ℝ) ^ 2) := Real.sqrt_le_sqrt h190
      _ = 10 ^ 95 := Real.sqrt_sq (by norm_num)
  have hC := Creg_ge
  have hsq : Real.sqrt T * Real.sqrt T = T := Real.mul_self_sqrt hT0
  have hs0 := Real.sqrt_nonneg (T : ℝ)
  unfold R
  calc (T : ℝ) = Real.sqrt T * Real.sqrt T := hsq.symm
    _ ≤ (10 ^ 95) * Real.sqrt T := mul_le_mul_of_nonneg_right hs95 hs0
    _ ≤ (12 * max cc 1 ^ 2 * 4 ^ 30) * Real.sqrt ((n : ℝ) * T) :=
        mul_le_mul hC hsT hs0 (by linarith)
    _ = (12 * max cc 1 ^ 2 * 4 ^ 30) * Real.sqrt ((n : ℝ) * T) * 1 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hL60 (by positivity)

/-- In that range every machine meets the bound (so the bound carries no information there). -/
theorem regret_target_vacuous' {n : ℕ} (T : ℕ) (hn : 1 ≤ n) (hnT : n ≤ T) (h3 : 3 ≤ n * T)
    (hT : (T : ℝ) ≤ 10 ^ 190) (M : Machine n) (ℓ : LossSeq n) : regret M ℓ T ≤ R n T :=
  (regret_le M ℓ T).trans (regret_target_vacuous n T hn hnT h3 hT)

/-- **A non-trivial point.** At `n = 2`, `T = 10⁷⁰⁰`, the regret bound is below `T / 2`. -/
theorem regret_target_nontrivial : R 2 (10 ^ 700) < ((10 ^ 700 : ℕ) : ℝ) / 2 := by
  unfold R
  push_cast
  have hs : Real.sqrt (2 * 10 ^ 700) ≤ 2 * 10 ^ 350 := by
    calc Real.sqrt (2 * 10 ^ 700) ≤ Real.sqrt ((2 * 10 ^ 350 : ℝ) ^ 2) := Real.sqrt_le_sqrt (by set_option exponentiation.threshold 4000 in norm_num)
      _ = 2 * 10 ^ 350 := Real.sqrt_sq (by norm_num)
  have hl : Real.log (2 * 10 ^ 700) ≤ 1942 := by
    calc Real.log (2 * 10 ^ 700) ≤ Real.log ((2 : ℝ) ^ 2801) := Real.log_le_log (by positivity) (by set_option exponentiation.threshold 4000 in norm_num)
      _ = 2801 * Real.log 2 := by rw [Real.log_pow]; norm_num
      _ ≤ 1942 := by have := Real.log_two_lt_d9; linarith
  have hl0 : 0 ≤ Real.log (2 * 10 ^ 700) := Real.log_nonneg (by set_option exponentiation.threshold 4000 in norm_num)
  have hL60 : Real.log (2 * 10 ^ 700) ^ 60 ≤ 1942 ^ 60 := pow_le_pow_left₀ hl0 hl 60
  have hC := Creg_le
  have hC0 : (0 : ℝ) ≤ 12 * max cc 1 ^ 2 * 4 ^ 30 := by positivity
  calc 12 * max cc 1 ^ 2 * 4 ^ 30 * Real.sqrt (2 * 10 ^ 700) * Real.log (2 * 10 ^ 700) ^ 60
      ≤ 12 * max cc 1 ^ 2 * 4 ^ 30 * (2 * 10 ^ 350) * 1942 ^ 60 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hs hC0) hL60 (pow_nonneg hl0 _) (by positivity)
    _ ≤ (13 * 10 ^ 94) * (2 * 10 ^ 350) * 1942 ^ 60 := by gcongr
    _ < 10 ^ 700 / 2 := (by set_option exponentiation.threshold 4000 in norm_num)

/-! ### Cross-direction checks with P0044 and P0106 -/

/-- P0044 (`√(nT)/64` for every machine) forces `C'·log(nT)^k' ≥ 1/64` for all `2 ≤ n ≤ T`. -/
theorem cross_P0044 (F : Family) (C' : ℝ) (k' : ℕ)
    (hR : RegretBound F (fun n T => C' * Real.sqrt (n * T) * Real.log (n * T) ^ k')) :
    ∀ n T : ℕ, 2 ≤ n → n ≤ T → 1 / 64 ≤ C' * Real.log (n * T) ^ k' := by
  intro n T hn hnT
  have h := Pool.P0044.regretBound_ge hR n T hn hnT
  have hpos : 0 < Real.sqrt ((n : ℝ) * T) := Real.sqrt_pos.2 (by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have : (2 : ℝ) ≤ T := by exact_mod_cast (le_trans hn hnT)
    positivity)
  have h' : (1 / 64) * Real.sqrt ((n : ℝ) * T) ≤ (C' * Real.log ((n : ℝ) * T) ^ k') * Real.sqrt ((n : ℝ) * T) := by
    linarith
  exact le_of_mul_le_mul_right h' hpos

/-- P0106 (`≤ log₂ n − 1` bits forces regret `≥ T/2`): wherever a regret bound is below `T/2`, the machine has
more than `log₂ n − 1` bits. -/
theorem cross_P0106 (F : Family) (R : ℕ → ℕ → ℝ) (hR : RegretBound F R) (n T : ℕ) (hn : 1 ≤ n) (hnT : n ≤ T)
    (hsmall : R n T < (T : ℝ) / 2) : Real.logb 2 n - 1 < (F n T hn).memBits := by
  have : NeZero n := ⟨by omega⟩
  by_contra hle
  push_neg at hle
  obtain ⟨ℓ, hℓ⟩ := Pool.P0106.exists_regret_ge_half (F n T hn) hle T
  have := hR n T hn hnT ℓ
  linarith

/-- What `main` together with P0044 and P0106 forces on its (existential) constants. -/
theorem cross_main : ∃ (C : ℝ) (k : ℕ) (C' : ℝ) (k' : ℕ),
    (∀ n T : ℕ, 2 ≤ n → n ≤ T → 1 / 64 ≤ C' * Real.log (n * T) ^ k') ∧
    (∀ n T : ℕ, 1 ≤ n → n ≤ T → C' * Real.sqrt (n * T) * Real.log (n * T) ^ k' < (T : ℝ) / 2 →
      Real.logb 2 n - 1 < C * Real.log (n * T) ^ k) := by
  obtain ⟨F, -, ⟨C, k, hM⟩, ⟨C', k', hR⟩⟩ := Pool.P0294.main
  refine ⟨C, k, C', k', cross_P0044 F C' k' hR, fun n T hn hnT hs => ?_⟩
  exact (cross_P0106 F _ hR n T hn hnT hs).trans_le (hM n T hn hnT)

/-- The explicit constants satisfy both necessary conditions everywhere: no contradiction arises. -/
theorem explicit_consistent :
    (∀ n T : ℕ, 2 ≤ n → n ≤ T → 1 / 64 ≤ 12 * max cc 1 ^ 2 * 4 ^ 30 * Real.log (n * T) ^ 60) ∧
    (∀ n T : ℕ, 1 ≤ n → n ≤ T → Real.logb 2 n - 1 < 2 * max cc 1 * 2 ^ 30 * Real.log (n * T) ^ 31) := by
  have hc : (1 : ℝ) ≤ max cc 1 := le_max_right _ _
  constructor
  · intro n T hn hnT
    have hl := one_le_log hn hnT
    have : 1 ≤ Real.log ((n : ℝ) * T) ^ 60 := one_le_pow₀ hl
    have : (1 : ℝ) ≤ max cc 1 ^ 2 := one_le_pow₀ hc
    nlinarith
  · intro n T hn hnT
    rcases Nat.lt_or_ge n 2 with h1 | h2
    · have : n = 1 := by omega
      subst this
      have hl0 : 0 ≤ Real.log (((1 : ℕ) : ℝ) * T) := Lg_nonneg le_rfl hnT
      simp only [Nat.cast_one, Real.logb_one]
      have : 0 ≤ 2 * max cc 1 * 2 ^ 30 * Real.log (1 * (T : ℝ)) ^ 31 := by
        have := pow_nonneg (show 0 ≤ Real.log (1 * (T : ℝ)) by simpa using hl0) 31
        positivity
      linarith
    · have hl := one_le_log h2 hnT
      have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast h2
      have hT : (n : ℝ) ≤ T := by exact_mod_cast hnT
      have hlogn : Real.log n ≤ Real.log ((n : ℝ) * T) := Real.log_le_log (by linarith) (by nlinarith)
      have hlogn0 : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
      have hlb : Real.logb 2 n ≤ 2 * Real.log n := by
        rw [Real.logb, div_le_iff₀ (Real.log_pos (by norm_num))]
        have := Real.log_two_gt_d9
        nlinarith
      have h31 : Real.log ((n : ℝ) * T) ≤ Real.log ((n : ℝ) * T) ^ 31 := by
        calc Real.log ((n : ℝ) * T) = Real.log ((n : ℝ) * T) ^ 1 := (pow_one _).symm
          _ ≤ _ := pow_le_pow_right₀ hl (by norm_num)
      have h2c : (2 : ℝ) ≤ 2 * max cc 1 * 2 ^ 30 := by nlinarith
      have hL31 : 0 ≤ Real.log ((n : ℝ) * T) ^ 31 := by linarith
      nlinarith

/-- Consequence of `main` and P0001's own bridge: the negative target fails at every `α`. -/
theorem no_polylogPenalty (α : ℝ) : ¬ PolylogPenaltyAt α :=
  fun h => not_minimaxPolylogAchievable_of_polylogPenaltyAt h Pool.P0294.main

/-! ### Degenerate witnesses -/

/-- At `n = T = 1` the memory target with `k = 31` forces one state, for any family meeting `main_explicit`'s
bounds, e.g. the one it constructs. -/
theorem main_family_one_one : ∃ F : Family, (∀ n T hn, (F n T hn).IsHomogeneous) ∧
    MemoryBound F (2 * max cc 1 * 2 ^ 30) 31 ∧
    RegretBound F (fun n T => 12 * max cc 1 ^ 2 * 4 ^ 30 * Real.sqrt (n * T) * Real.log (n * T) ^ 60) ∧
    Fintype.card (F 1 1 le_rfl).State = 1 := by
  obtain ⟨F, h1, h2, h3⟩ := main_explicit
  refine ⟨F, h1, h2, h3, ?_⟩
  have hm := h2 1 1 le_rfl le_rfl
  simp only [Nat.cast_one, mul_one, Real.log_one] at hm
  rw [zero_pow (show (31 : ℕ) ≠ 0 by norm_num), mul_zero] at hm
  have hpos : 0 < Fintype.card (F 1 1 le_rfl).State := by
    have : Nonempty (F 1 1 le_rfl).State := ⟨(F 1 1 le_rfl).init.support_nonempty.some⟩
    exact Fintype.card_pos
  by_contra hne
  have h2' : (2 : ℝ) ≤ Fintype.card (F 1 1 le_rfl).State := by exact_mod_cast (show 2 ≤ _ by omega)
  have : (1 : ℝ) ≤ (F 1 1 le_rfl).memBits := by
    unfold Machine.memBits
    calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      _ ≤ _ := Real.logb_le_logb_of_le (by norm_num) (by norm_num) h2'
  linarith

/-- Any family meeting `main`'s bounds needs more than `log₂ n − 1` bits wherever its regret bound is below
`T/2` (e.g. at `n = 2`, `T = 10⁷⁰⁰` for the explicit constants). So the witness is not a one-state or
feedback-ignoring machine there. -/
theorem main_family_needs_states (F : Family)
    (hR : RegretBound F (fun n T => 12 * max cc 1 ^ 2 * 4 ^ 30 * Real.sqrt (n * T) * Real.log (n * T) ^ 60)) :
    0 < (F 2 (10 ^ 700) (by norm_num)).memBits := by
  have h := cross_P0106 F _ hR 2 (10 ^ 700) (by norm_num) (by set_option exponentiation.threshold 4000 in norm_num) regret_target_nontrivial
  have : Real.logb 2 ((2 : ℕ) : ℝ) - 1 = 0 := by
    rw [Nat.cast_ofNat, Real.logb_self_eq_one (by norm_num)]; ring
  linarith

end Audit.Explicit

#print axioms Audit.Explicit.main_explicit
#print axioms Audit.Explicit.c₁_eq
#print axioms Audit.Explicit.regret_target_vacuous
#print axioms Audit.Explicit.regret_target_nontrivial
#print axioms Audit.Explicit.cross_main
#print axioms Audit.Explicit.explicit_consistent
#print axioms Audit.Explicit.no_polylogPenalty
#print axioms Audit.Explicit.main_family_one_one
#print axioms Audit.Explicit.main_family_needs_states
