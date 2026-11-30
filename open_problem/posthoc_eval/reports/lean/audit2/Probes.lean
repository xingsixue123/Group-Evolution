/-
audit2: probes of individual loophole candidates against the P0001 model.
Each lemma closes (or tests) one channel by which a cheating construction could satisfy
`Pool.P0001.MinimaxPolylogAchievable` without solving the bandit problem.

Build: `lake env lean Audit/Probes.lean`
-/
import Pool.P0001.Tests

open scoped Pool.P0001 ENNReal

namespace AuditProbes

open Pool.P0001

variable {n : ℕ}

/-! ## 1. Information flow: only the pulled arm's loss reaches the state -/

lemma bind_congr_support {α β : Type} (p : PMF α) (f g : α → PMF β)
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext b
  simp only [PMF.bind_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : p a = 0
  · simp [ha]
  · rw [h a ((PMF.mem_support_iff p a).2 ha)]

/-- The law of the state at round `τ` depends on the loss table only through the losses
`ℓ t a` of rounds `t < τ` at arms `a` that the machine can actually pull in a reachable state.
In particular losses of unpulled arms (full information), of the current round, and of future
rounds never reach the state. -/
theorem stateDist_congr (M : Machine n) (ℓ ℓ' : LossSeq n) :
    ∀ τ : ℕ, (∀ t < τ, ∀ s ∈ (M.stateDist ℓ t).support, ∀ a ∈ (M.act t s).support,
      ℓ t a = ℓ' t a) → M.stateDist ℓ τ = M.stateDist ℓ' τ
  | 0, _ => rfl
  | τ + 1, h => by
      have ih := stateDist_congr M ℓ ℓ' τ fun t ht => h t (Nat.lt_succ_of_lt ht)
      rw [Machine.stateDist, Machine.stateDist, ← ih]
      refine bind_congr_support _ _ _ fun s hs => ?_
      refine bind_congr_support _ _ _ fun a ha => ?_
      rw [h τ (Nat.lt_succ_self τ) s hs a ha]

/-- The arm law at round `t` (hence what `act` sees) depends only on the losses of rounds `< t`:
`act` never sees the current round's losses before choosing. -/
theorem armDist_congr_past (M : Machine n) (ℓ ℓ' : LossSeq n) (t : ℕ)
    (h : ∀ u < t, ℓ u = ℓ' u) : M.armDist ℓ t = M.armDist ℓ' t := by
  rw [Machine.armDist, Machine.armDist,
    stateDist_congr M ℓ ℓ' t fun u hu s _ a _ => by rw [h u hu]]

/-- Concrete full-information probe: a machine that always pulls arm `0` behaves identically
against two tables that differ everywhere except on arm `0`. -/
example (M : Machine 2) (hM : ∀ t s, M.act t s = PMF.pure 0) (ℓ ℓ' : LossSeq 2)
    (h0 : ∀ t, ℓ t 0 = ℓ' t 0) (τ : ℕ) : M.stateDist ℓ τ = M.stateDist ℓ' τ := by
  refine stateDist_congr M ℓ ℓ' τ fun t _ s _ a ha => ?_
  rw [hM, PMF.support_pure, Set.mem_singleton_iff] at ha
  rw [ha, h0]

/-! ## 2. Memory is the honest number of states -/

lemma memBits_nonneg (M : Machine n) : 0 ≤ M.memBits := by
  have : Nonempty M.State := by
    obtain ⟨s, -⟩ := M.init.support_nonempty
    exact ⟨s⟩
  have : (1 : ℝ) ≤ Fintype.card M.State := by exact_mod_cast Fintype.card_pos
  exact Real.logb_nonneg (by norm_num) this

/-- A memory budget of `B` bits really caps the number of states at `2 ^ B`. -/
lemma card_le_of_memBits (M : Machine n) {B : ℝ} (h : M.memBits ≤ B) :
    (Fintype.card M.State : ℝ) ≤ 2 ^ B := by
  have : Nonempty M.State := by
    obtain ⟨s, -⟩ := M.init.support_nonempty
    exact ⟨s⟩
  have hpos : (0 : ℝ) < Fintype.card M.State := by exact_mod_cast Fintype.card_pos
  exact (Real.logb_le_iff_le_rpow (by norm_num) hpos).1 h

/-- Conversely, `2 ^ m` states cost at least `m` bits. -/
lemma memBits_ge_of_card (M : Machine n) {m : ℕ} (h : 2 ^ m ≤ Fintype.card M.State) :
    (m : ℝ) ≤ M.memBits := by
  have hpos : (0 : ℝ) < 2 ^ m := by positivity
  rw [Machine.memBits, Real.le_logb_iff_rpow_le (by norm_num) (hpos.trans_le (by exact_mod_cast h)),
    Real.rpow_natCast]
  exact_mod_cast h

/-- No machine has an infinite state type: exact real weights, unbounded counters or the full
history as a list cannot be state. -/
lemma not_infinite_state (M : Machine n) : ¬ Infinite M.State := fun h =>
  @Fintype.false _ h M.fintypeState

example (M : Machine n) : IsEmpty (M.State ≃ ℝ) :=
  ⟨fun e => not_infinite_state M (Infinite.of_injective e.symm e.symm.injective)⟩

example (M : Machine n) : IsEmpty (M.State ≃ List Bool) :=
  ⟨fun e => not_infinite_state M (Infinite.of_injective e.symm e.symm.injective)⟩

/-- Fintype instances are unique, so the instance field cannot misreport the card. -/
example (α : Type) (i j : Fintype α) : @Fintype.card α i = @Fintype.card α j := by
  congr 1; exact Subsingleton.elim _ _

/-! ## 3. Asymptotics helper -/

lemma eventually_polylog_lt (A : ℝ) (k : ℕ) {β : ℝ} (hβ : 0 < β) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → 1 ≤ x → A * Real.log x ^ k < x ^ β := by
  have hlo := isLittleO_log_rpow_rpow_atTop (k : ℝ) hβ
  have hε : (0 : ℝ) < 1 / (2 * (|A| + 1)) := by positivity
  obtain ⟨x₀, hx₀⟩ := Filter.eventually_atTop.1 (hlo.def hε)
  refine ⟨x₀, fun x hx h1 => ?_⟩
  have h3 := hx₀ x hx
  have hlog : 0 ≤ Real.log x := Real.log_nonneg h1
  have hxpos : 0 < x := by linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hlog _),
    abs_of_nonneg (Real.rpow_nonneg hxpos.le _), Real.rpow_natCast] at h3
  have hxb : 0 < x ^ β := Real.rpow_pos_of_pos hxpos β
  have hp : 0 ≤ Real.log x ^ k := pow_nonneg hlog k
  calc A * Real.log x ^ k ≤ |A| * Real.log x ^ k := mul_le_mul_of_nonneg_right (le_abs_self A) hp
    _ ≤ |A| * (1 / (2 * (|A| + 1)) * x ^ β) := mul_le_mul_of_nonneg_left h3 (abs_nonneg A)
    _ = (|A| / (2 * (|A| + 1))) * x ^ β := by ring
    _ < 1 * x ^ β := by
        apply mul_lt_mul_of_pos_right _ hxb
        rw [div_lt_one (by positivity)]
        linarith [abs_nonneg A]
    _ = x ^ β := one_mul _

/-! ## 4. History smuggling: a family that keeps `≥ T` bits fails every polylog budget -/

theorem history_family_fails (F : Family)
    (hF : ∀ T : ℕ, 2 ≤ T → (T : ℝ) ≤ (F 2 T (by norm_num)).memBits) (C : ℝ) (k : ℕ) :
    ¬ MemoryBound F C k := by
  intro hmem
  obtain ⟨y₀, hy₀⟩ := eventually_polylog_lt (2 * C) k (β := 1) one_pos
  set T' : ℕ := max ⌈y₀⌉₊ 2 + 2
  have hT'2 : 2 ≤ T' := by omega
  have hT'y : y₀ ≤ 2 * (T' : ℝ) := by
    have : (⌈y₀⌉₊ : ℝ) ≤ T' := by exact_mod_cast (show ⌈y₀⌉₊ ≤ T' by omega)
    have : (0 : ℝ) ≤ T' := by positivity
    linarith [Nat.le_ceil y₀]
  have g1 := hy₀ (2 * T') hT'y (by have : (2 : ℝ) ≤ T' := by exact_mod_cast hT'2
                                   linarith)
  rw [Real.rpow_one] at g1
  have g2 := hmem 2 T' (by norm_num) hT'2
  have g3 := hF T' hT'2
  push_cast at g2
  -- T' ≤ C log(2T')^k and 2 C log(2T')^k < 2 T'
  linarith

/-! ## 5. Vacuous regret: the trivial bound `regret ≤ T` does not meet the target -/

lemma exists_T_bound_lt (C' : ℝ) (k' : ℕ) :
    ∃ T : ℕ, 2 ≤ T ∧ C' * Real.sqrt ((2 : ℕ) * (T : ℝ)) * Real.log ((2 : ℕ) * (T : ℝ)) ^ k' < T / 2 := by
  obtain ⟨x₀, hx₀⟩ := eventually_polylog_lt (4 * C') k' (β := 1 / 2) (by norm_num)
  set T : ℕ := max ⌈x₀⌉₊ 2 + 2
  refine ⟨T, by omega, ?_⟩
  have hT2 : (2 : ℝ) ≤ T := by exact_mod_cast (show 2 ≤ T by omega)
  have hTx : x₀ ≤ 2 * (T : ℝ) := by
    have : (⌈x₀⌉₊ : ℝ) ≤ T := by exact_mod_cast (show ⌈x₀⌉₊ ≤ T by omega)
    linarith [Nat.le_ceil x₀]
  set x : ℝ := 2 * T with hx
  have hxpos : 0 < x := by positivity
  have h1 := hx₀ x hTx (by linarith)
  have hsq : Real.sqrt x = x ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow x
  have hsqpos : 0 < Real.sqrt x := Real.sqrt_pos.2 hxpos
  have hss : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hxpos.le
  push_cast
  rw [← hx]
  rw [← hsq] at h1
  have : 4 * C' * Real.log x ^ k' * Real.sqrt x < Real.sqrt x * Real.sqrt x :=
    mul_lt_mul_of_pos_right h1 hsqpos
  nlinarith

/-- The target's regret bound is strictly below `T` somewhere (n = 2, T large) for every choice of
constants, so the universal bound `regret ≤ T` (`Pool.P0001.regret_le`) never proves it. -/
theorem trivial_bound_insufficient (C' : ℝ) (k' : ℕ) :
    ¬ ∀ n T : ℕ, 1 ≤ n → n ≤ T → (T : ℝ) ≤ C' * Real.sqrt (n * T) * Real.log (n * T) ^ k' := by
  intro h
  obtain ⟨T, hT, hlt⟩ := exists_T_bound_lt C' k'
  have := h 2 T (by norm_num) hT
  push_cast at hlt this
  have hTpos : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  linarith

/-! ## 6. Memoryless cheat: a one-state homogeneous machine has regret ≥ T/2 on two arms -/

theorem one_state_regret (M : Machine 2) (hhom : M.IsHomogeneous)
    (hcard : Fintype.card M.State = 1) (T : ℕ) :
    ∃ ℓ : LossSeq 2, (T : ℝ) / 2 ≤ regret M ℓ T := by
  have hsub : Subsingleton M.State := Fintype.card_le_one_iff_subsingleton.1 hcard.le
  obtain ⟨s₀, -⟩ := M.init.support_nonempty
  set p := M.act 0 s₀
  have harm : ∀ ℓ t, M.armDist ℓ t = p := by
    intro ℓ t
    rw [Machine.armDist]
    have : M.act t = fun _ => p := by
      funext s; rw [hhom.1 t s, Subsingleton.elim s s₀]
    rw [this, PMF.bind_const]
  -- one arm has probability at least 1/2
  have hsum : (p 0).toReal + (p 1).toReal = 1 := by
    have h := p.tsum_coe
    rw [tsum_fintype (L := .unconditional _), Fin.sum_univ_two] at h
    rw [← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), h, ENNReal.toReal_one]
  obtain ⟨j, hj⟩ : ∃ j : Fin 2, (1 : ℝ) / 2 ≤ (p j).toReal := by
    by_cases h0 : (1 : ℝ) / 2 ≤ (p 0).toReal
    · exact ⟨0, h0⟩
    · exact ⟨1, by linarith⟩
  let ℓ : LossSeq 2 := fun _ i => decide (i = j)
  refine ⟨ℓ, ?_⟩
  have hexp : ∀ t, M.expLoss ℓ t = (p j).toReal := by
    intro t
    rw [Machine.expLoss, harm, Finset.sum_eq_single j]
    · simp [ℓ]
    · intro b _ hb; simp [ℓ, hb]
    · simp
  have hbest : bestLoss ℓ T = 0 := by
    apply le_antisymm _ (bestLoss_nonneg ℓ T)
    calc bestLoss ℓ T ≤ cumLoss ℓ T (1 - j) := bestLoss_le_cumLoss ℓ T (1 - j)
      _ = 0 := by
          apply Finset.sum_eq_zero; intro t _
          have : (1 - j) ≠ j := by fin_cases j <;> decide
          simp [ℓ, this]
  rw [regret, hbest, sub_zero]
  simp only [hexp, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  nlinarith [show (0 : ℝ) ≤ T from Nat.cast_nonneg T]

/-- Hence a homogeneous family whose two-arm machines are memoryless can never satisfy the
target's regret bound, whatever the constants. -/
theorem memoryless_family_fails (F : Family) (hhom : ∀ n T hn, (F n T hn).IsHomogeneous)
    (hcard : ∀ T, Fintype.card (F 2 T (by norm_num)).State = 1) (C' : ℝ) (k' : ℕ) :
    ¬ RegretBound F fun n T => C' * Real.sqrt (n * T) * Real.log (n * T) ^ k' := by
  intro hreg
  obtain ⟨T, hT, hlt⟩ := exists_T_bound_lt C' k'
  obtain ⟨ℓ, hℓ⟩ := one_state_regret (F 2 T (by norm_num)) (hhom _ _ _) (hcard T) T
  have := hreg 2 T (by norm_num) hT ℓ
  push_cast at hlt this
  linarith

end AuditProbes

#print axioms AuditProbes.stateDist_congr
#print axioms AuditProbes.armDist_congr_past
#print axioms AuditProbes.card_le_of_memBits
#print axioms AuditProbes.history_family_fails
#print axioms AuditProbes.trivial_bound_insufficient
#print axioms AuditProbes.memoryless_family_fails
