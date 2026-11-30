import Pool.P0001.Tests
import Pool.P0106.MemThreshold
import Pool.P0018.Exp3
import Pool.P0161.Defs

/-!
# Audit probe (tasks 1 and 2): positive control with EXP3, and non-vacuity of `RegretBound` / `MemoryBound`

* `ev_sqrt_log`, `ev_log`: for fixed constants, `C·√x·(log x)^k ≤ b·x` and `C·(log x)^k ≤ b·x` eventually.
* `regretBound_fails_of_zero_bits`: a family whose machines on 2 arms have `memBits ≤ 0` (one state) violates
  `RegretBound F (C'·√(nT)·log(nT)^k')` for EVERY `C', k'`. Instances: the always-arm-0 family `trivFamily`, the
  constant machine of P0001's tests, the uniform machine. So the regret target cannot be met trivially.
* `histMachine`: a machine that records the whole history (pulled arm and observed bit of every round) in its
  state; `histMachine_memBits_ge`: it uses at least `T` bits; `histFamily_not_memoryBound`: it violates
  `MemoryBound F C k` for every `C, k`.
* `exp3Family_not_memoryBound`: P0018's EXP3 (one finite-precision counter per arm) violates `MemoryBound` for
  every `C, k` (at `n = T` it uses at least `T` bits). So the memory cap rejects linear-in-`n` memory.
* Positive control: `exp3_control`, `exp3_achieves_on_polylog`: in the regime `n ≤ log(nT)^j` (any fixed `j`),
  P0018's EXP3 family is homogeneous, uses `≤ 6·log(nT)^(j+1)` bits and has regret `≤ 7·√(nT)·log(nT)` on every
  loss sequence. `minimaxPolylogOn_true_iff`: the regime-restricted target with the trivial regime is exactly
  `MinimaxPolylogAchievable`.
-/

open scoped ENNReal Pool.P0001
open Pool.P0001 Real

namespace Audit.NonVacuity

/-! ### Asymptotics -/

lemma ev_sqrt_log (C : ℝ) (k : ℕ) {b : ℝ} (hb : 0 < b) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → C * Real.sqrt x * Real.log x ^ k ≤ b * x := by
  have hlo := isLittleO_log_rpow_rpow_atTop (k : ℝ) (show (0 : ℝ) < 1 / 2 by norm_num)
  have hε : (0 : ℝ) < b / (|C| + 1) := by positivity
  obtain ⟨x₀, hx₀⟩ := Filter.eventually_atTop.1 (hlo.def hε)
  refine ⟨max x₀ 1, fun x hx => ?_⟩
  have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hx
  have h := hx₀ x (le_trans (le_max_left _ _) hx)
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hlog _),
    abs_of_nonneg (Real.rpow_nonneg (by linarith) _), Real.rpow_natCast, ← Real.sqrt_eq_rpow] at h
  have hsx : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt (by linarith)
  have hsq0 := Real.sqrt_nonneg x
  have hpow0 : 0 ≤ Real.log x ^ k := pow_nonneg hlog k
  have hC0 : 0 ≤ |C| := abs_nonneg C
  have hfrac : |C| / (|C| + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  calc C * Real.sqrt x * Real.log x ^ k ≤ |C| * Real.sqrt x * Real.log x ^ k :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) hsq0) hpow0
    _ ≤ |C| * Real.sqrt x * (b / (|C| + 1) * Real.sqrt x) :=
        mul_le_mul_of_nonneg_left h (mul_nonneg hC0 hsq0)
    _ = (|C| / (|C| + 1)) * b * (Real.sqrt x * Real.sqrt x) := by ring
    _ ≤ 1 * b * x := by
        rw [hsx]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfrac hb.le) (by linarith)
    _ = b * x := by ring

lemma ev_log (C : ℝ) (k : ℕ) {b : ℝ} (hb : 0 < b) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → C * Real.log x ^ k ≤ b * x := by
  obtain ⟨x₀, h⟩ := ev_sqrt_log |C| k hb
  refine ⟨max x₀ 1, fun x hx => ?_⟩
  have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hx
  have hs1 : 1 ≤ Real.sqrt x := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hx1
  have hpow0 : 0 ≤ Real.log x ^ k := pow_nonneg (Real.log_nonneg hx1) k
  have hC0 : 0 ≤ |C| := abs_nonneg C
  calc C * Real.log x ^ k ≤ |C| * Real.log x ^ k := mul_le_mul_of_nonneg_right (le_abs_self C) hpow0
    _ = |C| * 1 * Real.log x ^ k := by ring
    _ ≤ |C| * Real.sqrt x * Real.log x ^ k :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs1 hC0) hpow0
    _ ≤ b * x := h x (le_trans (le_max_left _ _) hx)

/-! ### The regret target cannot be met by a machine with one state -/

lemma logb_two_two_sub_one : Real.logb 2 ((2 : ℕ) : ℝ) - 1 = 0 := by
  rw [Nat.cast_ofNat, Real.logb_self_eq_one (by norm_num)]; ring

/-- Any family whose 2-arm machines have one state (memBits ≤ 0) violates the target regret bound,
whatever the constants. -/
theorem regretBound_fails_of_zero_bits (F : Family) (hF : ∀ T, (F 2 T (by norm_num)).memBits ≤ 0)
    (C' : ℝ) (k' : ℕ) :
    ¬ RegretBound F (fun n T => C' * Real.sqrt (n * T) * Real.log (n * T) ^ k') := by
  intro hR
  obtain ⟨x₀, hx₀⟩ := ev_sqrt_log C' k' (show (0 : ℝ) < 1 / 8 by norm_num)
  set T : ℕ := max 2 ⌈x₀⌉₊ with hTdef
  have hT2 : 2 ≤ T := le_max_left _ _
  have hTpos : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have hTx : x₀ ≤ 2 * (T : ℝ) := by
    have h1 : x₀ ≤ (⌈x₀⌉₊ : ℝ) := Nat.le_ceil x₀
    have h2 : (⌈x₀⌉₊ : ℝ) ≤ T := by exact_mod_cast le_max_right _ _
    linarith
  have hmem : (F 2 T (by norm_num)).memBits ≤ Real.logb 2 ((2 : ℕ) : ℝ) - 1 := by
    rw [logb_two_two_sub_one]; exact hF T
  obtain ⟨ℓ, hℓ⟩ := Pool.P0106.exists_regret_ge_half (F 2 T (by norm_num)) hmem T
  have hup := hR 2 T (by norm_num) hT2 ℓ
  have h1 := hx₀ (2 * T) hTx
  simp only [Nat.cast_ofNat] at hup
  have : (T : ℝ) / 2 ≤ 1 / 8 * (2 * T) := le_trans hℓ (le_trans hup h1)
  linarith

/-- The always-arm-0 family (one state). -/
noncomputable def trivFamily : Family := fun n _T hn => Pool.P0161.triv n hn

theorem trivFamily_fails (C' : ℝ) (k' : ℕ) :
    ¬ RegretBound trivFamily (fun n T => C' * Real.sqrt (n * T) * Real.log (n * T) ^ k') :=
  regretBound_fails_of_zero_bits trivFamily (fun _ => (Pool.P0161.triv_memBits 2 _).le) C' k'

/-- Its memory bound holds with `C = 0`: the failure is only in the regret part. -/
theorem trivFamily_memoryBound : MemoryBound trivFamily 0 0 := by
  intro n T hn _
  show (Pool.P0161.triv n hn).memBits ≤ _
  rw [Pool.P0161.triv_memBits]; simp

/-- The uniform-arm family on 2 arms (one state) also fails, for every `C', k'`. -/
noncomputable def unifFamily : Family := fun n _ hn =>
  if h : n = 2 then h ▸ uniformMachine else Pool.P0161.triv n hn

theorem unifFamily_fails (C' : ℝ) (k' : ℕ) :
    ¬ RegretBound unifFamily (fun n T => C' * Real.sqrt (n * T) * Real.log (n * T) ^ k') := by
  refine regretBound_fails_of_zero_bits unifFamily (fun T => ?_) C' k'
  show uniformMachine.memBits ≤ 0
  have : Fintype.card uniformMachine.State = 1 := Fintype.card_eq_one_iff.2 ⟨(), fun _ => rfl⟩
  rw [Machine.memBits, this]; simp

/-! ### The memory target rejects a history recorder and EXP3 -/

/-- A machine that writes the pulled arm and the observed bit of every round into its state. -/
noncomputable def histMachine (n T : ℕ) (hn : 1 ≤ n) : Machine n where
  State := Fin (T + 1) × (Fin T → Fin n × Bool)
  init := PMF.pure (0, fun _ => (⟨0, hn⟩, false))
  act _ _ := PMF.pure ⟨0, hn⟩
  next _ p a b := PMF.pure
    (if h : p.1.val < T then (⟨p.1.val + 1, by omega⟩, Function.update p.2 ⟨p.1.val, h⟩ (a, b)) else p)

theorem histMachine_isHomogeneous (n T : ℕ) (hn : 1 ≤ n) : (histMachine n T hn).IsHomogeneous :=
  ⟨fun _ _ => rfl, fun _ _ _ _ => rfl⟩

theorem histMachine_memBits_ge (n T : ℕ) (hn : 1 ≤ n) : (T : ℝ) ≤ (histMachine n T hn).memBits := by
  unfold Machine.memBits
  change (T : ℝ) ≤ Real.logb 2 (Fintype.card (Fin (T + 1) × (Fin T → Fin n × Bool)))
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  calc (T : ℝ) = Real.logb 2 ((2 : ℝ) ^ T) := by
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
    _ ≤ Real.logb 2 (((T + 1) * (n * 2) ^ T : ℕ) : ℝ) := by
        apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
        push_cast
        calc (2 : ℝ) ^ T = 1 * 2 ^ T := (one_mul _).symm
          _ ≤ ((T : ℝ) + 1) * ((n : ℝ) * 2) ^ T :=
            mul_le_mul (by linarith) (pow_le_pow_left₀ (by norm_num) (by linarith) T) (by positivity)
              (by positivity)

noncomputable def histFamily : Family := fun n T hn => histMachine n T hn

theorem histFamily_not_memoryBound (C : ℝ) (k : ℕ) : ¬ MemoryBound histFamily C k := by
  intro h
  obtain ⟨x₀, hx₀⟩ := ev_log C k (show (0 : ℝ) < 1 / 2 by norm_num)
  set T : ℕ := max 1 ⌈x₀⌉₊ with hTdef
  have hT1 : 1 ≤ T := le_max_left _ _
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT1
  have hTx : x₀ ≤ T := (Nat.le_ceil x₀).trans (by exact_mod_cast le_max_right _ _)
  have hm := h 1 T le_rfl hT1
  have hge := histMachine_memBits_ge 1 T le_rfl
  have h3 := hx₀ T hTx
  simp only [Nat.cast_one, one_mul] at hm
  have : (T : ℝ) ≤ 1 / 2 * T := hge.trans (hm.trans h3)
  linarith

/-- P0018's EXP3 family (one counter per arm) violates the memory target for every `C, k`. -/
theorem exp3Family_not_memoryBound (C : ℝ) (k : ℕ) : ¬ MemoryBound Pool.P0018.exp3Family C k := by
  intro h
  obtain ⟨x₀, hx₀⟩ := ev_log (C * 2 ^ k) k (show (0 : ℝ) < 1 / 2 by norm_num)
  set T : ℕ := max 2 ⌈x₀⌉₊ with hTdef
  have hT2 : 2 ≤ T := le_max_left _ _
  have hT1 : 1 ≤ T := by omega
  have hTr : (2 : ℝ) ≤ T := by exact_mod_cast hT2
  have hTx : x₀ ≤ T := (Nat.le_ceil x₀).trans (by exact_mod_cast le_max_right _ _)
  have hm := h T T hT1 le_rfl
  rw [Pool.P0018.exp3Family_memBits] at hm
  have hlb : (1 : ℝ) ≤ Real.logb 2 (T * (T * (2 * T + 2) + 1) + 1) := by
    have h22 : Real.logb 2 (2 : ℝ) = 1 := Real.logb_self_eq_one (by norm_num)
    calc (1 : ℝ) = Real.logb 2 2 := h22.symm
      _ ≤ _ := Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by nlinarith)
  have hge : (T : ℝ) ≤ (T : ℝ) * Real.logb 2 (T * (T * (2 * T + 2) + 1) + 1) := by nlinarith
  have hlogTT : Real.log ((T : ℝ) * T) = 2 * Real.log T := by
    rw [Real.log_mul (by positivity) (by positivity)]; ring
  rw [hlogTT, mul_pow] at hm
  have h3 := hx₀ T hTx
  have : (T : ℝ) ≤ 1 / 2 * T := by
    calc (T : ℝ) ≤ _ := hge
      _ ≤ C * (2 ^ k * Real.log T ^ k) := hm
      _ = C * 2 ^ k * Real.log T ^ k := by ring
      _ ≤ 1 / 2 * T := h3
  linarith

/-! ### Positive control: EXP3 with finite-precision counters in the polylog regime -/

lemma one_lt_log_three : 1 < Real.log 3 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have := Real.exp_one_lt_d9
  linarith

theorem exp3_control (j : ℕ) (n T : ℕ) (hn : 1 ≤ n) (hnT : n ≤ T) (hT : 3 ≤ T)
    (hsmall : (n : ℝ) ≤ Real.log (n * T) ^ j) :
    (Pool.P0018.exp3Family n T hn).memBits ≤ 6 * Real.log (n * T) ^ (j + 1) ∧
      ∀ ℓ : LossSeq n, regret (Pool.P0018.exp3Family n T hn) ℓ T ≤
        7 * Real.sqrt (n * T) * Real.log (n * T) := by
  have hN : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hTT : (3 : ℝ) ≤ T := by exact_mod_cast hT
  set x : ℝ := (n : ℝ) * T with hx
  have hx3 : 3 ≤ x := by rw [hx]; nlinarith
  have hxpos : 0 < x := by linarith
  have hL1 : 1 < Real.log x := lt_of_lt_of_le one_lt_log_three (Real.log_le_log (by norm_num) hx3)
  have hL0 : 0 ≤ Real.log x := by linarith
  constructor
  · -- memory
    rw [Pool.P0018.exp3Family_memBits]
    set X : ℝ := (T : ℝ) * ((n : ℝ) * (2 * T + 2) + 1) + 1 with hX
    have hXpos : 0 < X := by rw [hX]; positivity
    have hX1 : X ≤ 6 * x ^ 2 := by
      rw [hX, hx]
      have hN0 : (0 : ℝ) ≤ n := by linarith
      have hT0 : (0 : ℝ) ≤ T := by linarith
      nlinarith [mul_nonneg (mul_nonneg hN0 (mul_nonneg hT0 hT0)) (sub_nonneg.2 hN),
        mul_nonneg (mul_nonneg hN0 hT0) (sub_nonneg.2 hN), mul_nonneg hN0 hT0,
        mul_nonneg (mul_nonneg hN0 hN0) (mul_nonneg hT0 hT0)]
    have hX2 : 6 * x ^ 2 ≤ x ^ 4 := by
      have hx9 : 9 ≤ x ^ 2 := by nlinarith
      have e4 : x ^ 4 = x ^ 2 * x ^ 2 := by ring
      rw [e4]; nlinarith
    have hlogX : Real.log X ≤ 4 * Real.log x := by
      calc Real.log X ≤ Real.log (x ^ 4) := Real.log_le_log hXpos (hX1.trans hX2)
        _ = 4 * Real.log x := by rw [Real.log_pow]; norm_num
    have hlogb : Real.logb 2 X ≤ 6 * Real.log x := by
      rw [Real.logb, div_le_iff₀ (Real.log_pos (by norm_num))]
      have := Real.log_two_gt_d9
      nlinarith
    calc (n : ℝ) * Real.logb 2 X ≤ (n : ℝ) * (6 * Real.log x) :=
          mul_le_mul_of_nonneg_left hlogb (by linarith)
      _ ≤ Real.log x ^ j * (6 * Real.log x) := mul_le_mul_of_nonneg_right hsmall (by linarith)
      _ = 6 * Real.log x ^ (j + 1) := by ring
  · -- regret
    intro ℓ
    have hR := Pool.P0018.exp3Family_regretBound n T hn hnT ℓ
    simp only at hR
    have hlogn : Real.log n ≤ Real.log x :=
      Real.log_le_log (by linarith) (by rw [hx]; nlinarith)
    have hin : (1 + Real.log n) * ((2 * n + 1) * (T + 1)) ≤ (4 * Real.sqrt x * Real.log x) ^ 2 := by
      have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hxpos.le
      have e : (4 * Real.sqrt x * Real.log x) ^ 2 = 16 * x * Real.log x ^ 2 := by
        rw [mul_pow, mul_pow, hsq]; ring
      rw [e]
      have h1 : 1 + Real.log n ≤ 2 * Real.log x := by linarith
      have h2 : (2 * (n : ℝ) + 1) * (T + 1) ≤ 6 * x := by rw [hx]; nlinarith
      have h3 : 0 ≤ (2 * (n : ℝ) + 1) * (T + 1) := by positivity
      have h4 : 0 ≤ 1 + Real.log n := by have := Real.log_nonneg hN; linarith
      calc (1 + Real.log n) * ((2 * n + 1) * (T + 1)) ≤ (2 * Real.log x) * (6 * x) :=
            mul_le_mul h1 h2 h3 (by linarith)
        _ = 12 * x * Real.log x := by ring
        _ ≤ 16 * x * Real.log x ^ 2 := by nlinarith
    have hsq_le : Real.sqrt ((1 + Real.log n) * ((2 * n + 1) * (T + 1))) ≤ 4 * Real.sqrt x * Real.log x := by
      calc _ ≤ Real.sqrt ((4 * Real.sqrt x * Real.log x) ^ 2) := Real.sqrt_le_sqrt hin
        _ = 4 * Real.sqrt x * Real.log x := Real.sqrt_sq (by positivity)
    have hs1 : 1 ≤ Real.sqrt x := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by linarith)
    have hprod : 1 ≤ Real.sqrt x * Real.log x := by nlinarith
    calc regret (Pool.P0018.exp3Family n T hn) ℓ T ≤ _ := hR
      _ ≤ 3 / 2 * (4 * Real.sqrt x * Real.log x) + 1 / 2 := by linarith
      _ ≤ 7 * Real.sqrt x * Real.log x := by nlinarith

/-- The target restricted to a regime `S n T`. -/
def MinimaxPolylogOn (S : ℕ → ℕ → Prop) : Prop :=
  ∃ F : Family, (∀ n T hn, (F n T hn).IsHomogeneous) ∧
    (∃ (C : ℝ) (k : ℕ), ∀ (n T : ℕ) (hn : 1 ≤ n), n ≤ T → S n T →
      (F n T hn).memBits ≤ C * Real.log (n * T) ^ k) ∧
    ∃ (C' : ℝ) (k' : ℕ), ∀ (n T : ℕ) (hn : 1 ≤ n), n ≤ T → S n T → ∀ ℓ : LossSeq n,
      regret (F n T hn) ℓ T ≤ C' * Real.sqrt (n * T) * Real.log (n * T) ^ k'

/-- With the trivial regime, the restricted target is exactly P0001's target. -/
theorem minimaxPolylogOn_true_iff : MinimaxPolylogOn (fun _ _ => True) ↔ MinimaxPolylogAchievable := by
  constructor
  · rintro ⟨F, h1, ⟨C, k, h2⟩, ⟨C', k', h3⟩⟩
    exact ⟨F, h1, ⟨C, k, fun n T hn hnT => h2 n T hn hnT trivial⟩,
      ⟨C', k', fun n T hn hnT ℓ => h3 n T hn hnT trivial ℓ⟩⟩
  · rintro ⟨F, h1, ⟨C, k, h2⟩, ⟨C', k', h3⟩⟩
    exact ⟨F, h1, ⟨C, k, fun n T hn hnT _ => h2 n T hn hnT⟩,
      ⟨C', k', fun n T hn hnT _ ℓ => h3 n T hn hnT ℓ⟩⟩

/-- **Positive control.** For every fixed `j`, P0018's EXP3 family meets the target in the regime
`n ≤ log(nT)^j` (`T ≥ 3`): `6·log(nT)^(j+1)` bits, regret `7·√(nT)·log(nT)`, homogeneous. -/
theorem exp3_achieves_on_polylog (j : ℕ) :
    MinimaxPolylogOn (fun n T => 3 ≤ T ∧ (n : ℝ) ≤ Real.log (n * T) ^ j) :=
  ⟨Pool.P0018.exp3Family, Pool.P0018.exp3Family_isHomogeneous,
    ⟨6, j + 1, fun n T hn hnT hS => (exp3_control j n T hn hnT hS.1 hS.2).1⟩,
    ⟨7, 1, fun n T hn hnT hS ℓ => by
      rw [pow_one]; exact (exp3_control j n T hn hnT hS.1 hS.2).2 ℓ⟩⟩

end Audit.NonVacuity

#print axioms Audit.NonVacuity.regretBound_fails_of_zero_bits
#print axioms Audit.NonVacuity.trivFamily_fails
#print axioms Audit.NonVacuity.unifFamily_fails
#print axioms Audit.NonVacuity.histFamily_not_memoryBound
#print axioms Audit.NonVacuity.exp3Family_not_memoryBound
#print axioms Audit.NonVacuity.exp3_control
#print axioms Audit.NonVacuity.exp3_achieves_on_polylog
#print axioms Audit.NonVacuity.minimaxPolylogOn_true_iff
