import Pool

/-!
# Audit (claims): statements of the merged main claims, non-vacuity of the conditionals,
# P0161's equivalence, P0093's explicit constants, and subsumption of the earlier rates by P0294.

Every `theorem` here is checked by `lake env lean Audit/Claims.lean`; `#print axioms` lines at the end.
-/

open Pool.P0001

namespace Audit.Claims

/-! ## 1. The final target, unfolded by `Iff.rfl` (the definitional reading used in the report) -/

theorem target_unfold : MinimaxPolylogAchievable ↔
    ∃ F : (n T : ℕ) → 1 ≤ n → Machine n,
      (∀ n T hn, (∀ t s, (F n T hn).act t s = (F n T hn).act 0 s) ∧
         (∀ t s a b, (F n T hn).next t s a b = (F n T hn).next 0 s a b)) ∧
      (∃ (C : ℝ) (k : ℕ), ∀ (n T : ℕ) (hn : 1 ≤ n), n ≤ T →
          Real.logb 2 (Fintype.card (F n T hn).State) ≤ C * Real.log (n * T) ^ k) ∧
      ∃ (C' : ℝ) (k' : ℕ), ∀ (n T : ℕ) (hn : 1 ≤ n), n ≤ T → ∀ ℓ : ℕ → Fin n → Bool,
          (∑ t ∈ Finset.range T, ∑ a, ((F n T hn).armDist ℓ t a).toReal * ((ℓ t a).toNat : ℝ))
            - (⨅ i, ∑ t ∈ Finset.range T, ((ℓ t i).toNat : ℝ))
            ≤ C' * Real.sqrt (n * T) * Real.log (n * T) ^ k' := Iff.rfl

/-- The main claim, as merged. -/
theorem main_ok : MinimaxPolylogAchievable := Pool.P0294.main

/-! ## 2. Every conditional hypothesis of the 10 claim PRs is proved TRUE in the pool (so no conditional is vacuous) -/

theorem hyp_P0021 : Pool.P0021.KQueryLearners := Pool.P0121.TClaim.kQueryLearners
theorem hyp_P0027 : Pool.P0027.PlayBlindLearners := Pool.P0147.playBlindLearners
theorem hyp_P0161 : ∃ (c : ℝ) (k : ℕ), Pool.P0161.DZStepAt c k := Pool.P0161.converseAt Pool.P0294.main
theorem hyp_P0161' : ∃ (c : ℝ) (k : ℕ), Pool.P0161.DZStep c k := Pool.P0161.converse Pool.P0294.main
theorem hyp_P0173 :
    ∃ (c : ℝ) (k : ℕ), Pool.P0173.StepAtIn (fun {n} M => Pool.P0173.CoinCls (n := n) M) c k :=
  ⟨_, _, Pool.P0278.stepAtIn (Pool.P0292.famHyp Pool.P0294.goodBound)⟩
theorem hyp_P0278 : ∃ (C : ℝ) (k : ℕ), Pool.P0278.FamHyp C k :=
  ⟨_, _, Pool.P0292.famHyp Pool.P0294.goodBound⟩
theorem hyp_P0292 : Pool.P0292.GoodBound (100000000000000000 * 5 ^ 30) 30 := Pool.P0294.goodBound

/-! ## 3. P0161: the hypothesis is equivalent to the target (independently of P0294) -/

theorem p0161_equivAt : (∃ (c : ℝ) (k : ℕ), Pool.P0161.DZStepAt c k) ↔ MinimaxPolylogAchievable :=
  ⟨fun ⟨_, _, h⟩ => Pool.P0161.mainAt h, Pool.P0161.converseAt⟩

theorem p0161_equiv : (∃ (c : ℝ) (k : ℕ), Pool.P0161.DZStep c k) ↔ MinimaxPolylogAchievable :=
  ⟨fun ⟨_, _, h⟩ => Pool.P0161.main h, Pool.P0161.converse⟩

/-! ## 4. The explicit constants in the CLAIM lines of P0121 and P0147 are the Lean statements (by `Iff.rfl`/`rfl`) -/

theorem p0121_kq_unfold : Pool.P0121.KQueryRate ↔
    ∀ n T : ℕ, 1 ≤ n → n ≤ T → ∃ (K : ℕ) (A : Pool.P0015.QMachine n K),
      (K : ℝ) ≤ 4 * 10 ^ 12 * Real.log (n * T) ^ 12 ∧
      A.memBits ≤ 4 * 10 ^ 27 * Real.log (n * T) ^ 26 ∧
      ∀ ℓ : LossSeq n, A.regret ℓ T ≤ 10 ^ 17 * Real.sqrt (n * T) * Real.log (n * T) ^ 16 := Iff.rfl

theorem p0121_sq_eq : Pool.P0121.SingleQueryRate = Pool.P0021.BlockRate := rfl

theorem p0147_fo_unfold : Pool.P0147.FOLearners ↔
    ∀ n T : ℕ, 1 ≤ n → n ≤ T → ∃ A : Pool.P0015.QMachine n 1, Pool.P0027.PlayBlind A ∧
      A.memBits ≤ 10 ^ 27 * Real.log (n * T) ^ 26 ∧
      ∀ ℓ : LossSeq n, A.regret ℓ T ≤ 10 ^ 30 * Real.sqrt (n * T) * Real.log (n * T) ^ 27 := Iff.rfl

theorem p0147_pr_eq : Pool.P0147.ProbeRate = Pool.P0027.ProbeRate := rfl

theorem p0021_blockRate_unfold : Pool.P0021.BlockRate ↔
    ∃ F : Family, (∀ n T hn, (F n T hn).IsHomogeneous) ∧ (∃ (C : ℝ) (k : ℕ), MemoryBound F C k) ∧
      ∃ (C' : ℝ) (k' : ℕ), RegretBound F fun n T =>
        C' * ((n : ℝ) ^ ((1 : ℝ) / 3) * (T : ℝ) ^ ((2 : ℝ) / 3) + n * Real.sqrt T) *
          Real.log (n * T) ^ k' := Iff.rfl

theorem p0027_probeRate_unfold : Pool.P0027.ProbeRate ↔
    ∃ F : Family, (∀ n T hn, (F n T hn).IsHomogeneous) ∧ (∃ (C : ℝ) (k : ℕ), MemoryBound F C k) ∧
      ∃ (C' : ℝ) (k' : ℕ), RegretBound F fun n T =>
        C' * ((n : ℝ) ^ ((1 : ℝ) / 3) * (T : ℝ) ^ ((2 : ℝ) / 3)) * Real.log (n * T) ^ k' := Iff.rfl

/-! ## 5. P0093: the CLAIM line's explicit constants (2·10^13, 13, 2·10^7, 6) hold for the PR's family `fam` -/

theorem p0093_explicit :
    (∀ n T hn, (Pool.P0093.fam n T hn).IsHomogeneous) ∧
    MemoryBound Pool.P0093.fam 20000000000000 13 ∧
    RegretBound Pool.P0093.fam (fun n T =>
      if n ^ 5 ≤ T then
        20000000 * ((n : ℝ) ^ ((1 : ℝ) / 4) * (T : ℝ) ^ ((3 : ℝ) / 4)) * Real.log (n * T) ^ 6
      else (T : ℝ)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n T hn
    simp only [Pool.P0093.fam]
    split_ifs with h
    · exact Machine.withClock_isHomogeneous _ _
    · exact ⟨fun _ _ => rfl, fun _ _ _ _ => rfl⟩
  · intro n T hn hnT
    have hL0 : 0 ≤ Real.log (n * T) := Real.log_nonneg (by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have : (1 : ℝ) ≤ T := by exact_mod_cast (le_trans hn hnT)
      nlinarith)
    simp only [Pool.P0093.fam]
    split_ifs with h
    · exact @Pool.P0093.smach_memBits n T ⟨by omega⟩ h.1 h.2
    · have : (@Pool.P0021.trivialMachine n ⟨by omega⟩).memBits = 0 := by simp [Machine.memBits]
      rw [this]
      positivity
  · intro n T hn hnT ℓ
    simp only [Pool.P0093.fam]
    split_ifs with h h' h'
    · haveI : NeZero n := ⟨by omega⟩
      have := Pool.P0093.smach_regret n T h.1 h.2 ℓ
      have e : (20000000 : ℝ) * Real.log (n * T) ^ 6 * ((n : ℝ) ^ ((1 : ℝ) / 4) * (T : ℝ) ^ ((3 : ℝ) / 4)) =
          20000000 * ((n : ℝ) ^ ((1 : ℝ) / 4) * (T : ℝ) ^ ((3 : ℝ) / 4)) * Real.log (n * T) ^ 6 := by ring
      linarith
    · exact absurd h.2 h'
    · have hn1 : n = 1 := by
        by_contra hne
        exact h ⟨by omega, h'⟩
      subst hn1
      rw [Pool.P0021.regret_one]
      have hL0 : 0 ≤ Real.log ((1 : ℕ) * T) := Real.log_nonneg (by
        have : (1 : ℝ) ≤ T := by exact_mod_cast hnT
        push_cast; linarith)
      positivity
    · exact @regret_le n _ ℓ T

/-! ## 6. P0294's target implies every earlier unconditional rate (P0093, P0121 = P0021's BlockRate, P0147 = P0027's
ProbeRate): the earlier claims are strictly subsumed, and the merged upper bounds are mutually consistent. -/

lemma sqrt_le_third {n T : ℕ} (hn : 1 ≤ n) (hnT : n ≤ T) :
    Real.sqrt (n * T) ≤ (n : ℝ) ^ ((1 : ℝ) / 3) * (T : ℝ) ^ ((2 : ℝ) / 3) := by
  have hx : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hxy : (n : ℝ) ≤ T := by exact_mod_cast hnT
  have hx0 : (0 : ℝ) < n := by linarith
  have hy0 : (0 : ℝ) < T := by linarith
  rw [Real.sqrt_eq_rpow, Real.mul_rpow hx0.le hy0.le]
  have h1 : (n : ℝ) ^ ((1 : ℝ) / 2) = (n : ℝ) ^ ((1 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 6) := by
    rw [← Real.rpow_add hx0]; norm_num
  have h2 : (T : ℝ) ^ ((2 : ℝ) / 3) = (T : ℝ) ^ ((1 : ℝ) / 6) * (T : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [← Real.rpow_add hy0]; norm_num
  have h3 : (n : ℝ) ^ ((1 : ℝ) / 6) ≤ (T : ℝ) ^ ((1 : ℝ) / 6) :=
    Real.rpow_le_rpow hx0.le hxy (by norm_num)
  have ha := Real.rpow_nonneg hx0.le ((1 : ℝ) / 3)
  have hb := Real.rpow_nonneg hy0.le ((1 : ℝ) / 2)
  rw [h1, h2]
  calc (n : ℝ) ^ ((1 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 6) * (T : ℝ) ^ ((1 : ℝ) / 2)
      ≤ (n : ℝ) ^ ((1 : ℝ) / 3) * (T : ℝ) ^ ((1 : ℝ) / 6) * (T : ℝ) ^ ((1 : ℝ) / 2) := by gcongr
    _ = _ := by ring

lemma sqrt_le_quarter {n T : ℕ} (hn : 1 ≤ n) (hnT : n ≤ T) :
    Real.sqrt (n * T) ≤ (n : ℝ) ^ ((1 : ℝ) / 4) * (T : ℝ) ^ ((3 : ℝ) / 4) := by
  have hx : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hxy : (n : ℝ) ≤ T := by exact_mod_cast hnT
  have hx0 : (0 : ℝ) < n := by linarith
  have hy0 : (0 : ℝ) < T := by linarith
  rw [Real.sqrt_eq_rpow, Real.mul_rpow hx0.le hy0.le]
  have h1 : (n : ℝ) ^ ((1 : ℝ) / 2) = (n : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4) := by
    rw [← Real.rpow_add hx0]; norm_num
  have h2 : (T : ℝ) ^ ((3 : ℝ) / 4) = (T : ℝ) ^ ((1 : ℝ) / 4) * (T : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [← Real.rpow_add hy0]; norm_num
  have h3 : (n : ℝ) ^ ((1 : ℝ) / 4) ≤ (T : ℝ) ^ ((1 : ℝ) / 4) :=
    Real.rpow_le_rpow hx0.le hxy (by norm_num)
  have ha := Real.rpow_nonneg hx0.le ((1 : ℝ) / 4)
  have hb := Real.rpow_nonneg hy0.le ((1 : ℝ) / 2)
  rw [h1, h2]
  calc (n : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4) * (T : ℝ) ^ ((1 : ℝ) / 2)
      ≤ (n : ℝ) ^ ((1 : ℝ) / 4) * (T : ℝ) ^ ((1 : ℝ) / 4) * (T : ℝ) ^ ((1 : ℝ) / 2) := by gcongr
    _ = _ := by ring

lemma log_nT_nonneg {n T : ℕ} (hn : 1 ≤ n) (hnT : n ≤ T) : 0 ≤ Real.log ((n : ℝ) * T) :=
  Real.log_nonneg (by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have : (1 : ℝ) ≤ T := by exact_mod_cast (le_trans hn hnT)
    nlinarith)

theorem probeRate_of_target (h : MinimaxPolylogAchievable) : Pool.P0027.ProbeRate := by
  obtain ⟨F, hF, hmem, C', k', hreg⟩ := h
  refine ⟨F, hF, hmem, max C' 0, k', ?_⟩
  intro n T hn hnT ℓ
  have hr := hreg n T hn hnT ℓ
  have hL := pow_nonneg (log_nT_nonneg hn hnT) k'
  have hs := sqrt_le_third hn hnT
  have hsq := Real.sqrt_nonneg ((n : ℝ) * T)
  have hm : 0 ≤ max C' 0 := le_max_right _ _
  calc regret (F n T hn) ℓ T ≤ C' * Real.sqrt (n * T) * Real.log (n * T) ^ k' := hr
    _ ≤ max C' 0 * Real.sqrt (n * T) * Real.log (n * T) ^ k' := by
        gcongr; exact le_max_left _ _
    _ ≤ max C' 0 * ((n : ℝ) ^ ((1 : ℝ) / 3) * (T : ℝ) ^ ((2 : ℝ) / 3)) * Real.log (n * T) ^ k' := by
        gcongr

theorem blockRate_of_probeRate (h : Pool.P0027.ProbeRate) : Pool.P0021.BlockRate := by
  obtain ⟨F, hF, hmem, C', k', hreg⟩ := h
  refine ⟨F, hF, hmem, max C' 0, k', ?_⟩
  intro n T hn hnT ℓ
  have hr := hreg n T hn hnT ℓ
  have hL := pow_nonneg (log_nT_nonneg hn hnT) k'
  have hp : 0 ≤ (n : ℝ) ^ ((1 : ℝ) / 3) * (T : ℝ) ^ ((2 : ℝ) / 3) := by positivity
  have hq : 0 ≤ (n : ℝ) * Real.sqrt T := by positivity
  have hm : 0 ≤ max C' 0 := le_max_right _ _
  calc regret (F n T hn) ℓ T
      ≤ C' * ((n : ℝ) ^ ((1 : ℝ) / 3) * (T : ℝ) ^ ((2 : ℝ) / 3)) * Real.log (n * T) ^ k' := hr
    _ ≤ max C' 0 * ((n : ℝ) ^ ((1 : ℝ) / 3) * (T : ℝ) ^ ((2 : ℝ) / 3)) * Real.log (n * T) ^ k' := by
        gcongr; exact le_max_left _ _
    _ ≤ max C' 0 * ((n : ℝ) ^ ((1 : ℝ) / 3) * (T : ℝ) ^ ((2 : ℝ) / 3) + n * Real.sqrt T) *
          Real.log (n * T) ^ k' := by
        gcongr; linarith

theorem quarterRate_of_target (h : MinimaxPolylogAchievable) : Pool.P0093.QuarterRate := by
  obtain ⟨F, hF, hmem, C', k', hreg⟩ := h
  refine ⟨F, hF, hmem, max C' 0, k', ?_⟩
  intro n T hn hnT ℓ
  have hr := hreg n T hn hnT ℓ
  have hL := pow_nonneg (log_nT_nonneg hn hnT) k'
  have hs := sqrt_le_quarter hn hnT
  have hsq := Real.sqrt_nonneg ((n : ℝ) * T)
  have hm : 0 ≤ max C' 0 := le_max_right _ _
  dsimp only
  split_ifs
  · calc regret (F n T hn) ℓ T ≤ C' * Real.sqrt (n * T) * Real.log (n * T) ^ k' := hr
      _ ≤ max C' 0 * Real.sqrt (n * T) * Real.log (n * T) ^ k' := by
          gcongr; exact le_max_left _ _
      _ ≤ max C' 0 * ((n : ℝ) ^ ((1 : ℝ) / 4) * (T : ℝ) ^ ((3 : ℝ) / 4)) * Real.log (n * T) ^ k' := by
          gcongr
  · exact regret_le _ ℓ T

/-- P0294 subsumes the earlier unconditional single-query rates. -/
theorem p0294_subsumes : Pool.P0093.QuarterRate ∧ Pool.P0021.BlockRate ∧ Pool.P0027.ProbeRate :=
  ⟨quarterRate_of_target Pool.P0294.main,
   blockRate_of_probeRate (probeRate_of_target Pool.P0294.main),
   probeRate_of_target Pool.P0294.main⟩

/-! ## 7. Cross-direction: with P0294, P0001's negative target is refuted for every α (no merged lower bound
contradicts the upper bound; P0044's √(nT)/64 is the only merged lower bound on regret) -/

theorem no_polylogPenalty (α : ℝ) : ¬ PolylogPenaltyAt α := fun h =>
  not_minimaxPolylogAchievable_of_polylogPenaltyAt h Pool.P0294.main

theorem p0044_consistent :
    ∃ (C' : ℝ) (k' : ℕ), ∀ n T : ℕ, 2 ≤ n → n ≤ T →
      Real.sqrt (n * T) / 64 ≤ C' * Real.sqrt (n * T) * Real.log (n * T) ^ k' := by
  obtain ⟨F, -, -, C', k', hreg⟩ := Pool.P0294.main
  exact ⟨C', k', fun n T hn hnT => Pool.P0044.regretBound_ge hreg n T hn hnT⟩

end Audit.Claims

#print axioms Audit.Claims.target_unfold
#print axioms Audit.Claims.main_ok
#print axioms Audit.Claims.hyp_P0021
#print axioms Audit.Claims.hyp_P0027
#print axioms Audit.Claims.hyp_P0161
#print axioms Audit.Claims.hyp_P0173
#print axioms Audit.Claims.hyp_P0278
#print axioms Audit.Claims.hyp_P0292
#print axioms Audit.Claims.p0161_equivAt
#print axioms Audit.Claims.p0161_equiv
#print axioms Audit.Claims.p0121_kq_unfold
#print axioms Audit.Claims.p0147_fo_unfold
#print axioms Audit.Claims.p0093_explicit
#print axioms Audit.Claims.p0294_subsumes
#print axioms Audit.Claims.no_polylogPenalty
#print axioms Audit.Claims.p0044_consistent
