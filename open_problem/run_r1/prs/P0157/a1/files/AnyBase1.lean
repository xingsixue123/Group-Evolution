import Pool.P0144.AnyBase
import Pool.P0147.Proof

/-!
# Anytime and subsampled base learner with rate `Õ(n^{1/3}m^{2/3})` for all `n ≤ T`

P0144's doubling construction `anyM` over a fixed-horizon family, for a general rate `r` (nonnegative, monotone
and concave in the horizon), instantiated with `rate1 n m = n^{1/3}m^{2/3}` and P0147's family.
-/

open Pool.P0001 Pool.P0069 Pool.P0055 Pool.P0144 Finset

namespace Pool.P0157

variable {n : ℕ} (F : Family)

/-- **Anytime regret** of P0144's `anyM` for a general rate `r`: every prefix `m ≤ T` costs at most
`(log₂ T + 1)·(max C' 0·r(n, m)·log(nT)^k' + n)`. -/
theorem anyM_regret_le_r (r : ℝ → ℝ → ℝ) (hr0 : ∀ {n m : ℝ}, 0 ≤ n → 0 ≤ m → 0 ≤ r n m)
    (hrm : ∀ {n a b : ℝ}, 0 ≤ n → 0 ≤ a → a ≤ b → r n a ≤ r n b) (C' : ℝ) (k' : ℕ)
    (hF : RegretBound F fun n T => C' * r n T * Real.log (n * T) ^ k')
    (n T : ℕ) (hn : 1 ≤ n) (hnT : n ≤ T) (ℓ : LossSeq n) (m : ℕ) (hm : m ≤ T) :
    regret (anyM F n T hn) ℓ m ≤
      (Nat.log 2 T + 1) * (max C' 0 * r n m * Real.log (n * T) ^ k' + n) := by
  haveI : NeZero n := ⟨by omega⟩
  set X : ℝ := max C' 0 * r n m * Real.log (n * T) ^ k' + n with hX
  set b : ℕ → ℝ := fun j => if n ≤ 2 ^ j then C' * r n (2 ^ j) * Real.log (n * 2 ^ j) ^ k'
    else (2 ^ j : ℝ) with hb
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlogpos : ∀ H : ℕ, 1 ≤ H → 0 ≤ Real.log (n * H) := fun H hH =>
    Real.log_nonneg (by
      have : (1 : ℝ) ≤ H := by exact_mod_cast hH
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith)
  -- every per-epoch bound is a valid bound (prefix), and is nonnegative
  have hbj : ∀ j (ℓ' : LossSeq n) m', m' ≤ 2 ^ j → regret (epM F n hn j) ℓ' m' ≤ b j := by
    intro j ℓ' m' hm'
    simp only [epM, hb]
    split_ifs with h
    · exact regret_prefix_le _ (fun ℓ'' => by
        have := hF n (2 ^ j) hn h ℓ''
        simpa using this) ℓ' hm'
    · exact (regret_le _ ℓ' m').trans (by exact_mod_cast hm')
  have hb0 : ∀ j, 0 ≤ b j := by
    intro j
    have h := hbj j (fun _ _ => false) 0 (Nat.zero_le _)
    simp only [hb]
    split_ifs with h'
    · have h2 := hF n (2 ^ j) hn h' (fun _ _ => false)
      rw [regret_zero_seq] at h2
      simpa using h2
    · positivity
  unfold anyM
  rw [regret_withClock_of_le _ _ _ _ (by omega)]
  have hcov : m ≤ start (fun i => 2 ^ i) 0 (Nat.log 2 T + 1) := by
    have h1 := start_pow (Nat.log 2 T + 1)
    have h2 := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) T
    omega
  refine (regret_chain_le (epM F n hn) (fun i => 2 ^ i) b hb0 hbj (Nat.log 2 T) 0 ℓ m hcov).trans ?_
  -- each charged term is ≤ X
  have hterm : ∀ j ∈ Finset.range (Nat.log 2 T + 1),
      (if start (fun i => 2 ^ i) 0 j < m then b (0 + j) else 0) ≤ X := by
    intro j hj
    have hX0 : 0 ≤ X := by
      have := hr0 hn0.le (Nat.cast_nonneg m (α := ℝ))
      have := hlogpos T (by omega)
      rw [hX]; positivity
    split_ifs with hs
    · have hjm : 2 ^ j ≤ m := by have := start_pow j; omega
      rw [zero_add]; simp only [hb]
      split_ifs with h
      · -- big epoch: monotone in the horizon
        have hjT : (2 : ℝ) ^ j ≤ T := by exact_mod_cast (le_trans hjm hm)
        have hlog : Real.log (n * 2 ^ j) ≤ Real.log (n * T) :=
          Real.log_le_log (by positivity) (by nlinarith)
        have hl0 : 0 ≤ Real.log (n * 2 ^ j) := by
          have := hlogpos (2 ^ j) (Nat.one_le_two_pow); simpa using this
        have hr : r n (2 ^ j) ≤ r n m :=
          hrm hn0.le (by positivity) (by exact_mod_cast hjm)
        have hrj : 0 ≤ r n (2 ^ j) := hr0 hn0.le (by positivity)
        have hp : Real.log (n * 2 ^ j) ^ k' ≤ Real.log (n * T) ^ k' := pow_le_pow_left₀ hl0 hlog k'
        have hp0 : 0 ≤ Real.log (n * 2 ^ j) ^ k' := pow_nonneg hl0 k'
        calc C' * r n (2 ^ j) * Real.log (n * 2 ^ j) ^ k'
            ≤ max C' 0 * r n (2 ^ j) * Real.log (n * 2 ^ j) ^ k' := by
              have := le_max_left C' 0; gcongr
          _ ≤ max C' 0 * r n m * Real.log (n * T) ^ k' := by
              have hm0 := le_max_right C' 0
              exact mul_le_mul (mul_le_mul_of_nonneg_left hr hm0) hp hp0
                (mul_nonneg hm0 (hr0 hn0.le (Nat.cast_nonneg m)))
          _ ≤ X := by rw [hX]; linarith
      · have : (2 : ℝ) ^ j ≤ n := by exact_mod_cast (le_of_lt (not_le.1 h))
        have := hr0 hn0.le (Nat.cast_nonneg m (α := ℝ))
        have := hlogpos T (by omega)
        have : 0 ≤ max C' 0 * r n m * Real.log (n * T) ^ k' := by positivity
        rw [hX]; linarith
    · exact hX0
  calc _ ≤ ∑ _j ∈ Finset.range (Nat.log 2 T + 1), X := Finset.sum_le_sum hterm
    _ = (Nat.log 2 T + 1) * X := by simp


/-! ## Subsampled anytime base (P0055) via Jensen -/

/-- **Subsampled base**: playing `anyM` every round and updating it only with probability `γ`
(P0055's `Sub`) has regret at most `(1/γ)·(log₂ T + 1)·(C'₊·r(n, γT)·log(nT)^k' + n)`. -/
theorem sub_anyM_regret_le_r (r : ℝ → ℝ → ℝ) (hr0 : ∀ {n m : ℝ}, 0 ≤ n → 0 ≤ m → 0 ≤ r n m)
    (hrm : ∀ {n a b : ℝ}, 0 ≤ n → 0 ≤ a → a ≤ b → r n a ≤ r n b)
    (hrc : ∀ {n : ℝ}, 0 ≤ n → ConcaveOn ℝ (Set.Ici 0) (r n)) (C' : ℝ) (k' : ℕ)
    (hF : RegretBound F fun n T => C' * r n T * Real.log (n * T) ^ k')
    (n T : ℕ) (hn : 1 ≤ n) (hnT : n ≤ T) {γ : ℝ} (hγ : 0 < γ) (h1 : γ ≤ 1) (ℓ : LossSeq n) :
    regret (Sub (anyM F n T hn) γ hγ.le h1) ℓ T ≤
      (1 / γ) * ((Nat.log 2 T + 1) * (max C' 0 * r n (γ * T) * Real.log (n * T) ^ k' + n)) := by
  haveI : NeZero n := ⟨by omega⟩
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hL : 0 ≤ Real.log (n * T) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have : (1 : ℝ) ≤ T := by exact_mod_cast (le_trans hn hnT)
    nlinarith)
  set f : ℝ → ℝ := fun x => (Nat.log 2 T + 1) * (max C' 0 * r n x * Real.log (n * T) ^ k' + n) with hf
  have hreg := regret_Sub_le (anyM F n T hn) (anyM_isHomogeneous F n T hn) hγ h1 ℓ T
    (fun m => f m) (fun ℓ' m hm => anyM_regret_le_r F r hr0 hrm C' k' hF n T hn hnT ℓ' m hm)
  refine hreg.trans ?_
  gcongr
  -- Jensen
  have hconc : ConcaveOn ℝ (Set.Ici 0) f := by
    have hc : 0 ≤ max C' 0 * Real.log (n * T) ^ k' := mul_nonneg (le_max_right _ _) (pow_nonneg hL _)
    have h2 := ((hrc hn0).smul hc).add_const (n : ℝ)
    have h3 := h2.smul (show (0 : ℝ) ≤ (Nat.log 2 T + 1 : ℝ) by positivity)
    have e : f = (Nat.log 2 T + 1 : ℝ) • ((max C' 0 * Real.log (n * T) ^ k') • r n + fun _ => (n : ℝ)) := by
      funext x; simp only [hf, Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
    rw [e]; exact h3
  have hw0 : ∀ F' ∈ (Finset.univ : Finset (Fin T → Bool)), 0 ≤ wt γ F' := fun F' _ => wt_nonneg hγ.le h1 F'
  have hj := hconc.le_map_sum hw0 (sum_wt γ T) (p := fun F' => (cnt (ext F') T : ℝ))
    (fun F' _ => Set.mem_Ici.2 (Nat.cast_nonneg _))
  simp only [smul_eq_mul] at hj
  rw [sum_wt_cnt] at hj
  exact hj



/-! ## The rate `n^{1/3}m^{2/3}` -/

/-- The rate shape of P0027's `ProbeRate`. -/
noncomputable def rate1 (n m : ℝ) : ℝ := n ^ ((1 : ℝ) / 3) * m ^ ((2 : ℝ) / 3)

lemma rate1_nonneg {n m : ℝ} (hn : 0 ≤ n) (hm : 0 ≤ m) : 0 ≤ rate1 n m := by
  unfold rate1; positivity

lemma rate1_mono {n a b : ℝ} (hn : 0 ≤ n) (ha : 0 ≤ a) (hab : a ≤ b) : rate1 n a ≤ rate1 n b := by
  unfold rate1
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha hab (by norm_num)) (Real.rpow_nonneg hn _)

lemma rate1_concave {n : ℝ} (hn : 0 ≤ n) : ConcaveOn ℝ (Set.Ici 0) (rate1 n) := by
  have h1 : ConcaveOn ℝ (Set.Ici (0 : ℝ)) fun m : ℝ => m ^ ((2 : ℝ) / 3) :=
    (Real.strictConcaveOn_rpow (by norm_num) (by norm_num)).concaveOn
  have := h1.smul (Real.rpow_nonneg hn ((1 : ℝ) / 3))
  have e : rate1 n = fun m : ℝ => n ^ ((1 : ℝ) / 3) • m ^ ((2 : ℝ) / 3) := by
    funext m; simp only [rate1, smul_eq_mul]
  rw [e]; exact this

/-- **S3 of P0136 (anytime and subsampled base) at rate `n^{1/3}m^{2/3}`, unconditional**: for all `1 ≤ n ≤ T`
there is a homogeneous single-query machine `A` with polylog memory, regret `≤ c·L^k·(n^{1/3}m^{2/3} + n)` at
**every** prefix `m ≤ T`, and whose subsampled version `Sub A γ` (P0055: play `A` every round, update it only with
probability `γ`) has regret `≤ c·L^k·(n^{1/3}(γT)^{2/3} + n)/γ` over `T` rounds, where `L = log(nT) + 1`. -/
def SubBaseRate1 : Prop :=
  ∃ (c : ℝ) (k : ℕ), ∀ (n T : ℕ) (hn : 1 ≤ n), n ≤ T → ∃ A : Machine n, A.IsHomogeneous ∧
    A.memBits ≤ c * (Real.log (n * T) + 1) ^ k ∧
    (∀ (ℓ : LossSeq n) (m : ℕ), m ≤ T → regret A ℓ m ≤
      c * (Real.log (n * T) + 1) ^ k *
        ((n : ℝ) ^ ((1 : ℝ) / 3) * (m : ℝ) ^ ((2 : ℝ) / 3) + n)) ∧
    ∀ (γ : ℝ) (hγ : 0 < γ) (h1 : γ ≤ 1) (ℓ : LossSeq n), regret (Sub A γ hγ.le h1) ℓ T ≤
      c * (Real.log (n * T) + 1) ^ k *
        ((n : ℝ) ^ ((1 : ℝ) / 3) * (γ * T) ^ ((2 : ℝ) / 3) + n) / γ

theorem subBaseRate1 : SubBaseRate1 := by
  obtain ⟨F, -, ⟨C, k, hM⟩, C', k', hR⟩ := Pool.P0147.probeRate
  have hF : RegretBound F fun n T => C' * rate1 n T * Real.log (n * T) ^ k' := by
    intro n T hn hnT ℓ; have := hR n T hn hnT ℓ; simpa [rate1, mul_assoc] using this
  set Cp := max C' 0 with hCp
  set Cm := max C 0 with hCm
  refine ⟨2 * (Cp + 1) + 4 + Cm, k + k' + 1, fun n T hn hnT => ⟨anyM F n T hn, anyM_isHomogeneous F n T hn,
    ?_, ?_, ?_⟩⟩
  all_goals
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast (le_trans hn hnT)
    have hl0 : 0 ≤ Real.log (n * T) := Real.log_nonneg (by nlinarith)
    set L := Real.log (n * T) + 1 with hLdef
    have hL1 : 1 ≤ L := by linarith
    have hLk : ∀ j ≤ k + k' + 1, L ^ j ≤ L ^ (k + k' + 1) := fun j hj => pow_le_pow_right₀ hL1 hj
    have hlk : ∀ j, Real.log (n * T) ^ j ≤ L ^ j := fun j => pow_le_pow_left₀ hl0 (by linarith) j
    have hCp0 : 0 ≤ Cp := le_max_right _ _
    have hCm0 : 0 ≤ Cm := le_max_right _ _
    have hN := natLog_add_one_le n T hn hnT
  · -- memory
    have h := anyM_memBits_le F C k hM n T hn hnT
    have h1 : Real.logb 2 ((Nat.log 2 T : ℕ) + 1) ≤ Real.logb 2 (T + 1) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) (by
        have : ((Nat.log 2 T : ℕ) : ℝ) ≤ T := by exact_mod_cast Nat.log_le_self 2 T
        linarith)
    have h2 := logb_succ_le n T hn hnT
    have h3 : Cm * Real.log (n * T) ^ k ≤ Cm * L ^ (k + k' + 1) :=
      mul_le_mul_of_nonneg_left ((hlk k).trans (hLk k (by omega))) hCm0
    have h4 : L ≤ L ^ (k + k' + 1) := by
      have := hLk 1 (by omega); simpa using this
    have h5 : 0 ≤ L ^ (k + k' + 1) := by positivity
    rw [← hCm] at h
    nlinarith
  · intro ℓ m hm
    have h := anyM_regret_le_r F rate1 rate1_nonneg rate1_mono C' k' hF n T hn hnT ℓ m hm
    rw [← hCp] at h
    have hr0 : 0 ≤ rate1 n m := rate1_nonneg (by positivity) (Nat.cast_nonneg m)
    have hX : Cp * rate1 n m * Real.log (n * T) ^ k' + n ≤ (Cp + 1) * L ^ k' * (rate1 n m + n) := by
      have := mul_le_mul_of_nonneg_left (hlk k') (mul_nonneg hCp0 hr0)
      have hLk1 : 1 ≤ L ^ k' := one_le_pow₀ hL1
      have : (n : ℝ) ≤ L ^ k' * n := by nlinarith
      nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ L) k']
    have hX0 : 0 ≤ Cp * rate1 n m * Real.log (n * T) ^ k' + n := by positivity
    have hstep : ((Nat.log 2 T : ℕ) + 1 : ℝ) * (Cp * rate1 n m * Real.log (n * T) ^ k' + n) ≤
        2 * L * ((Cp + 1) * L ^ k' * (rate1 n m + n)) :=
      mul_le_mul hN hX hX0 (by positivity)
    have hfin : 2 * L * ((Cp + 1) * L ^ k' * (rate1 n m + n)) ≤
        (2 * (Cp + 1) + 4 + Cm) * L ^ (k + k' + 1) * (rate1 n m + n) := by
      have hp : L * L ^ k' ≤ L ^ (k + k' + 1) := by
        rw [← pow_succ']; exact hLk (k' + 1) (by omega)
      have hrn : 0 ≤ rate1 n m + n := by positivity
      have : 2 * L * ((Cp + 1) * L ^ k' * (rate1 n m + n)) = 2 * (Cp + 1) * (L * L ^ k') * (rate1 n m + n) := by ring
      rw [this]
      have h6 : 2 * (Cp + 1) * (L * L ^ k') ≤ (2 * (Cp + 1) + 4 + Cm) * L ^ (k + k' + 1) := by
        have h7 : 0 ≤ L ^ (k + k' + 1) := by positivity
        nlinarith
      exact mul_le_mul_of_nonneg_right h6 hrn
    have := (h.trans hstep).trans hfin
    simpa [rate1, add_assoc] using this
  · intro γ hγ h1 ℓ
    have h := sub_anyM_regret_le_r F rate1 rate1_nonneg rate1_mono rate1_concave C' k' hF n T hn hnT hγ h1 ℓ
    rw [← hCp] at h
    have hγT : 0 ≤ γ * T := by positivity
    have hr0 : 0 ≤ rate1 n (γ * T) := rate1_nonneg (by positivity) hγT
    have hX : Cp * rate1 n (γ * T) * Real.log (n * T) ^ k' + n ≤ (Cp + 1) * L ^ k' * (rate1 n (γ * T) + n) := by
      have := mul_le_mul_of_nonneg_left (hlk k') (mul_nonneg hCp0 hr0)
      have hLk1 : 1 ≤ L ^ k' := one_le_pow₀ hL1
      have : (n : ℝ) ≤ L ^ k' * n := by nlinarith
      nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ L) k']
    have hX0 : 0 ≤ Cp * rate1 n (γ * T) * Real.log (n * T) ^ k' + n := by positivity
    have hstep : ((Nat.log 2 T : ℕ) + 1 : ℝ) * (Cp * rate1 n (γ * T) * Real.log (n * T) ^ k' + n) ≤
        2 * L * ((Cp + 1) * L ^ k' * (rate1 n (γ * T) + n)) :=
      mul_le_mul hN hX hX0 (by positivity)
    have hfin : 2 * L * ((Cp + 1) * L ^ k' * (rate1 n (γ * T) + n)) ≤
        (2 * (Cp + 1) + 4 + Cm) * L ^ (k + k' + 1) * (rate1 n (γ * T) + n) := by
      have hp : L * L ^ k' ≤ L ^ (k + k' + 1) := by
        rw [← pow_succ']; exact hLk (k' + 1) (by omega)
      have hrn : 0 ≤ rate1 n (γ * T) + n := by positivity
      have : 2 * L * ((Cp + 1) * L ^ k' * (rate1 n (γ * T) + n)) =
          2 * (Cp + 1) * (L * L ^ k') * (rate1 n (γ * T) + n) := by ring
      rw [this]
      have h6 : 2 * (Cp + 1) * (L * L ^ k') ≤ (2 * (Cp + 1) + 4 + Cm) * L ^ (k + k' + 1) := by
        have h7 : 0 ≤ L ^ (k + k' + 1) := by positivity
        nlinarith
      exact mul_le_mul_of_nonneg_right h6 hrn
    have hmain := mul_le_mul_of_nonneg_left ((hstep.trans hfin)) (by positivity : (0 : ℝ) ≤ 1 / γ)
    have := h.trans hmain
    rw [div_eq_mul_one_div _ γ]
    have e : (2 * (Cp + 1) + 4 + Cm) * L ^ (k + k' + 1) *
        ((n : ℝ) ^ ((1 : ℝ) / 3) * (γ * T) ^ ((2 : ℝ) / 3) + n) * (1 / γ) =
        1 / γ * ((2 * (Cp + 1) + 4 + Cm) * L ^ (k + k' + 1) * (rate1 n (γ * T) + n)) := by
      simp only [rate1]; ring
    rw [e]; exact this

end Pool.P0157
