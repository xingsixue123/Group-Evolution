import Pool.P0069.Restart
import Pool.P0121.Proof

/-!
# An anytime polylog-memory base learner (P0136's step S3)

* `regret_prefix_le`: a regret bound at horizon `L` holds at every prefix `m ≤ L` (zero-padding + causality).
* `anyM F n T`: doubling epochs (P0069's `chain`, epoch `j` of length `2^j` runs the family's machine for
  horizon `2^j`, or a constant arm while `2^j < n`), with a clock, so it is homogeneous.
  - `anyM_regret_le`: if `F` satisfies P0021's rate `C'·(n^{1/3}T^{2/3} + n√T)·log(nT)^k'`, then for every
    `m ≤ T`, `regret ≤ (4·max C' 0·log(nT)^k' + 2)·(n^{1/3} m^{2/3} + n√m)`.
  - `anyM_memBits_le`: `memBits ≤ max C 0·log(nT)^k + 2 log₂(T+1)` under `MemoryBound F C k`.
  - `regret_Sub_anyM_le`: with P0055's subsampled play (update w.p. `γ`), Jensen on `m^{2/3}` and `√m`
    gives `regret ≤ K·(n^{1/3} T^{2/3} γ^{-1/3} + n√(T/γ))` over `T` rounds.
* `anytimeBase`: all of the above, unconditionally, from P0121's `TClaim.singleQueryRate`.
-/

open Pool.P0001 Pool.P0069

namespace Pool.P0145

variable {n : ℕ}

/-- Zero-padding after round `m`. -/
def padZ (ℓ : LossSeq n) (m : ℕ) : LossSeq n := fun t a => if t < m then ℓ t a else false

lemma expLoss_padZ_lt (M : Machine n) (ℓ : LossSeq n) {m t : ℕ} (ht : t < m) :
    M.expLoss (padZ ℓ m) t = M.expLoss ℓ t := by
  have hs : M.stateDist (padZ ℓ m) t = M.stateDist ℓ t :=
    Pool.P0055.stateDist_congr M t (fun k hk => by
      funext a; simp [padZ, show k < m by omega])
  simp only [Machine.expLoss, Machine.armDist, hs, padZ, if_pos ht]

lemma expLoss_padZ_ge (M : Machine n) (ℓ : LossSeq n) {m t : ℕ} (ht : m ≤ t) :
    M.expLoss (padZ ℓ m) t = 0 := by
  simp [Machine.expLoss, padZ, show ¬ t < m by omega]

lemma cumLoss_padZ (ℓ : LossSeq n) {m L : ℕ} (h : m ≤ L) (i : Fin n) :
    cumLoss (padZ ℓ m) L i = cumLoss ℓ m i := by
  unfold cumLoss
  rw [← Finset.sum_range_add_sum_Ico _ h]
  have h2 : ∑ t ∈ Finset.Ico m L, (((padZ ℓ m) t i).toNat : ℝ) = 0 :=
    Finset.sum_eq_zero fun t ht => by
      simp [padZ, show ¬ t < m by have := (Finset.mem_Ico.1 ht).1; omega]
  rw [h2, add_zero]
  exact Finset.sum_congr rfl fun t ht => by simp [padZ, Finset.mem_range.1 ht]

lemma regret_padZ (M : Machine n) (ℓ : LossSeq n) {m L : ℕ} (h : m ≤ L) :
    regret M (padZ ℓ m) L = regret M ℓ m := by
  unfold regret
  have hb : bestLoss (padZ ℓ m) L = bestLoss ℓ m := by
    unfold bestLoss; congr 1; funext i; exact cumLoss_padZ ℓ h i
  rw [hb, ← Finset.sum_range_add_sum_Ico _ h]
  have h2 : ∑ t ∈ Finset.Ico m L, M.expLoss (padZ ℓ m) t = 0 :=
    Finset.sum_eq_zero fun t ht => expLoss_padZ_ge M ℓ (Finset.mem_Ico.1 ht).1
  rw [h2, add_zero]
  congr 1
  exact Finset.sum_congr rfl fun t ht => expLoss_padZ_lt M ℓ (Finset.mem_range.1 ht)

/-- **Horizon bounds are prefix bounds.** -/
theorem regret_prefix_le (M : Machine n) {L : ℕ} {B : ℝ} (hB : ∀ ℓ : LossSeq n, regret M ℓ L ≤ B)
    (ℓ : LossSeq n) {m : ℕ} (hm : m ≤ L) : regret M ℓ m ≤ B := by
  rw [← regret_padZ M ℓ hm]; exact hB _


/-! ### Geometric sums -/

lemma two_rpow_two_thirds_ge : (3 / 2 : ℝ) ≤ (2 : ℝ) ^ ((2 : ℝ) / 3) := by
  by_contra h
  push_neg at h
  have h0 : 0 ≤ (2 : ℝ) ^ ((2 : ℝ) / 3) := by positivity
  have h3 : ((2 : ℝ) ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) < (3 / 2 : ℝ) ^ (3 : ℕ) :=
    pow_lt_pow_left₀ h h0 (by norm_num)
  rw [← Real.rpow_mul_natCast (by norm_num)] at h3
  norm_num at h3

lemma sum_rpow_pow_le (J : ℕ) :
    ∑ j ∈ Finset.range (J + 1), ((2 : ℝ) ^ j) ^ ((2 : ℝ) / 3) ≤ 3 * ((2 : ℝ) ^ J) ^ ((2 : ℝ) / 3) := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_range_succ]
    have e : ((2 : ℝ) ^ (J + 1)) ^ ((2 : ℝ) / 3) =
        ((2 : ℝ) ^ J) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ ((2 : ℝ) / 3) := by
      rw [pow_succ, Real.mul_rpow (by positivity) (by norm_num)]
    rw [e]
    have hx : 0 ≤ ((2 : ℝ) ^ J) ^ ((2 : ℝ) / 3) := by positivity
    have := two_rpow_two_thirds_ge
    nlinarith

lemma sum_pow_two_le (J : ℕ) : ∑ j ∈ Finset.range (J + 1), (2 : ℝ) ^ j ≤ 2 * 2 ^ J := by
  induction J with
  | zero => simp
  | succ J ih => rw [Finset.sum_range_succ, pow_succ]; linarith

/-- Sums over the epochs `j` with `2^j ≤ m` are sums over `j ≤ log₂ m`. -/
lemma sum_ite_pow_le (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j) (r m : ℕ) :
    ∑ j ∈ Finset.range (r + 1), (if 2 ^ j ≤ m then f j else 0) ≤
      ∑ j ∈ Finset.range (Nat.log 2 m + 1), f j := by
  rw [← Finset.sum_filter]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro j hj
    simp only [Finset.mem_filter] at hj
    simp only [Finset.mem_range, Nat.lt_succ_iff]
    exact Nat.le_log_of_pow_le (by norm_num) hj.2
  · intro j _ _; exact hf j


/-! ### The anytime machine -/

/-- A one-state machine that always pulls arm `0`. -/
noncomputable def armZero (n : ℕ) [NeZero n] : Machine n where
  State := Unit
  init := PMF.pure ()
  act _ _ := PMF.pure 0
  next _ _ _ _ := PMF.pure ()

/-- The rate function of P0021's `BlockRate`. -/
noncomputable def rate (C' : ℝ) (k' : ℕ) (n T : ℕ) : ℝ :=
  C' * ((n : ℝ) ^ ((1 : ℝ) / 3) * (T : ℝ) ^ ((2 : ℝ) / 3) + n * Real.sqrt T) * Real.log (n * T) ^ k'

variable [NeZero n]

/-- Epoch `j`: the family's machine for horizon `2^j` (or a constant arm while `2^j < n`). -/
noncomputable def epochM (F : Family) (n : ℕ) [NeZero n] (j : ℕ) : Machine n :=
  if h : n ≤ 2 ^ j then F n (2 ^ j) (Nat.one_le_iff_ne_zero.2 (NeZero.ne n)) else armZero n

/-- The anytime machine for horizons up to `T`: doubling epochs, with a clock. -/
noncomputable def anyM (F : Family) (n : ℕ) [NeZero n] (T : ℕ) : Machine n :=
  (chain (epochM F n) (fun i => 2 ^ i) (Nat.log 2 T) 0).withClock T

lemma anyM_isHomogeneous (F : Family) (T : ℕ) : (anyM F n T).IsHomogeneous :=
  Machine.withClock_isHomogeneous _ _

lemma log_mul_nonneg (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) : 0 ≤ Real.log ((a : ℝ) * b) :=
  Real.log_nonneg (by
    have : (1 : ℝ) ≤ a := by exact_mod_cast ha
    have : (1 : ℝ) ≤ b := by exact_mod_cast hb
    nlinarith)

/-- Per-epoch bound. -/
noncomputable def bEp (C' : ℝ) (k' : ℕ) (n T j : ℕ) : ℝ :=
  if n ≤ 2 ^ j ∧ 2 ^ j ≤ T then
    max C' 0 * ((n : ℝ) ^ ((1 : ℝ) / 3) * ((2 : ℝ) ^ j) ^ ((2 : ℝ) / 3) + n * Real.sqrt ((2 : ℝ) ^ j)) *
      Real.log (n * T) ^ k'
  else (2 : ℝ) ^ j

lemma bEp_nonneg (C' : ℝ) (k' : ℕ) (T j : ℕ) (hT : 1 ≤ T) : 0 ≤ bEp C' k' n T j := by
  unfold bEp
  split_ifs
  · have := log_mul_nonneg n T (Nat.one_le_iff_ne_zero.2 (NeZero.ne n)) hT
    positivity
  · positivity

lemma epoch_regret_le (F : Family) {C' : ℝ} {k' : ℕ} (hreg : RegretBound F (rate C' k'))
    (T : ℕ) (hT : 1 ≤ T) (j : ℕ) (ℓ : LossSeq n) (m : ℕ) (hm : m ≤ 2 ^ j) :
    regret (epochM F n j) ℓ m ≤ bEp C' k' n T j := by
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.2 (NeZero.ne n)
  unfold bEp
  split_ifs with h
  · have hE : epochM F n j = F n (2 ^ j) hn1 := by unfold epochM; rw [dif_pos h.1]
    rw [hE]
    have hr := regret_prefix_le (F n (2 ^ j) hn1) (fun ℓ' => hreg n (2 ^ j) hn1 h.1 ℓ') ℓ hm
    refine hr.trans ?_
    unfold rate
    push_cast
    set X := (n : ℝ) ^ ((1 : ℝ) / 3) * ((2 : ℝ) ^ j) ^ ((2 : ℝ) / 3) + n * Real.sqrt ((2 : ℝ) ^ j)
    have hX : 0 ≤ X := by positivity
    have hl0 : 0 ≤ Real.log (n * (2 : ℝ) ^ j) := by
      have := log_mul_nonneg n (2 ^ j) hn1 (Nat.one_le_two_pow); push_cast at this; exact this
    have hl : Real.log (n * (2 : ℝ) ^ j) ≤ Real.log (n * T) := by
      apply Real.log_le_log (by positivity)
      have : ((2 : ℝ) ^ j) ≤ T := by exact_mod_cast h.2
      have : (0 : ℝ) ≤ n := by positivity
      nlinarith
    have hp : Real.log (n * (2 : ℝ) ^ j) ^ k' ≤ Real.log (n * T) ^ k' := pow_le_pow_left₀ hl0 hl k'
    calc C' * X * Real.log (n * (2 : ℝ) ^ j) ^ k' ≤ max C' 0 * X * Real.log (n * (2 : ℝ) ^ j) ^ k' := by
          have := le_max_left C' 0
          have : 0 ≤ X * Real.log (n * (2 : ℝ) ^ j) ^ k' := by positivity
          nlinarith
      _ ≤ max C' 0 * X * Real.log (n * T) ^ k' := by
          have : 0 ≤ max C' 0 * X := by positivity
          exact mul_le_mul_of_nonneg_left hp this
  · refine (regret_le _ ℓ m).trans ?_
    exact_mod_cast hm


/-- **Anytime regret of the doubling machine**: for every `m ≤ T`,
`regret ≤ (4·max C' 0·log(nT)^k' + 2)·(n^{1/3} m^{2/3} + n √m)`. -/
theorem anyM_regret_le (F : Family) {C' : ℝ} {k' : ℕ} (hreg : RegretBound F (rate C' k'))
    (T : ℕ) (hT : 1 ≤ T) (ℓ : LossSeq n) (m : ℕ) (hm : m ≤ T) :
    regret (anyM F n T) ℓ m ≤
      (4 * max C' 0 * Real.log (n * T) ^ k' + 2) *
        ((n : ℝ) ^ ((1 : ℝ) / 3) * (m : ℝ) ^ ((2 : ℝ) / 3) + n * Real.sqrt m) := by
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.2 (NeZero.ne n)
  set M := max C' 0 * Real.log (n * T) ^ k' with hMdef
  have hM : 0 ≤ M := by
    have := log_mul_nonneg n T hn1 hT
    positivity
  rcases Nat.eq_zero_or_pos m with h0 | hmpos
  · subst h0; rw [regret_zero]; simp
  unfold anyM
  rw [regret_withClock_of_le _ _ _ _ (by omega)]
  have hcov : m ≤ start (fun i => 2 ^ i) 0 (Nat.log 2 T + 1) := by
    have h1 := start_pow (Nat.log 2 T + 1)
    have h2 := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) T
    omega
  have hch := regret_chain_le (epochM F n) (fun i => 2 ^ i) (bEp C' k' n T)
    (fun j => bEp_nonneg C' k' T j hT)
    (fun j ℓ' m' hm' => epoch_regret_le F hreg T hT j ℓ' m' hm') (Nat.log 2 T) 0 ℓ m hcov
  refine hch.trans ?_
  -- per-term bound
  set g : ℕ → ℝ := fun j => M * ((n : ℝ) ^ ((1 : ℝ) / 3) * ((2 : ℝ) ^ j) ^ ((2 : ℝ) / 3) +
      n * Real.sqrt ((2 : ℝ) ^ j)) + (if 2 ^ j ≤ n - 1 then (2 : ℝ) ^ j else 0) with hg
  have hg0 : ∀ j, 0 ≤ g j := fun j => by
    simp only [hg]; have : 0 ≤ (if 2 ^ j ≤ n - 1 then (2 : ℝ) ^ j else 0) := by split_ifs <;> positivity
    positivity
  have hterm : ∀ j ∈ Finset.range (Nat.log 2 T + 1),
      (if start (fun i => 2 ^ i) 0 j < m then bEp C' k' n T (0 + j) else 0) ≤
        (if 2 ^ j ≤ m then g j else 0) := by
    intro j _
    have hs := start_pow j
    by_cases hj : 2 ^ j ≤ m
    · have : start (fun i => 2 ^ i) 0 j < m := by omega
      simp only [this, hj, if_true, zero_add]
      unfold bEp
      split_ifs with h1
      · have : 0 ≤ (if 2 ^ j ≤ n - 1 then (2 : ℝ) ^ j else 0) := by split_ifs <;> positivity
        simp only [hg, hMdef]; nlinarith [mul_comm (max C' 0) (Real.log (n * T) ^ k')]
      · have hlt : 2 ^ j ≤ n - 1 := by
          by_contra hc; exact h1 ⟨by omega, by omega⟩
        simp only [hg, hlt, if_true]
        have : 0 ≤ M * ((n : ℝ) ^ ((1 : ℝ) / 3) * ((2 : ℝ) ^ j) ^ ((2 : ℝ) / 3) +
            n * Real.sqrt ((2 : ℝ) ^ j)) := by positivity
        linarith
    · have : ¬ start (fun i => 2 ^ i) 0 j < m := by omega
      simp only [this, hj, if_false, le_refl]
  refine (Finset.sum_le_sum hterm).trans ?_
  refine (sum_ite_pow_le g hg0 (Nat.log 2 T) m).trans ?_
  set L := Nat.log 2 m
  have hL : 2 ^ L ≤ m := Nat.pow_log_le_self 2 (by omega)
  have hLr : ((2 : ℝ) ^ L) ≤ m := by exact_mod_cast hL
  -- split the sum
  have hsplit : ∑ j ∈ Finset.range (L + 1), g j =
      M * ((n : ℝ) ^ ((1 : ℝ) / 3) * ∑ j ∈ Finset.range (L + 1), ((2 : ℝ) ^ j) ^ ((2 : ℝ) / 3) +
        n * ∑ j ∈ Finset.range (L + 1), Real.sqrt ((2 : ℝ) ^ j)) +
      ∑ j ∈ Finset.range (L + 1), (if 2 ^ j ≤ n - 1 then (2 : ℝ) ^ j else 0) := by
    simp only [hg]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum]
  rw [hsplit]
  have h1 : ∑ j ∈ Finset.range (L + 1), ((2 : ℝ) ^ j) ^ ((2 : ℝ) / 3) ≤ 3 * (m : ℝ) ^ ((2 : ℝ) / 3) :=
    (sum_rpow_pow_le L).trans (by
      have := Real.rpow_le_rpow (by positivity) hLr (show (0 : ℝ) ≤ 2 / 3 by norm_num)
      linarith)
  have h2 : ∑ j ∈ Finset.range (L + 1), Real.sqrt ((2 : ℝ) ^ j) ≤ 4 * Real.sqrt m := by
    have := sum_sqrt_pow_le L
    have hs : Real.sqrt ((2 : ℝ) ^ L) ≤ Real.sqrt m := Real.sqrt_le_sqrt hLr
    have h22 : (2 + Real.sqrt 2) ≤ 4 := by
      have : Real.sqrt 2 ≤ 2 := by
        rw [Real.sqrt_le_left (by norm_num)]; norm_num
      linarith
    have : 0 ≤ Real.sqrt ((2 : ℝ) ^ L) := Real.sqrt_nonneg _
    nlinarith
  have h3 : ∑ j ∈ Finset.range (L + 1), (if 2 ^ j ≤ n - 1 then (2 : ℝ) ^ j else 0) ≤ 2 * n := by
    calc _ ≤ ∑ j ∈ Finset.range (L + 1), (if 2 ^ j ≤ n - 1 then (2 : ℝ) ^ j else 0) := le_refl _
      _ ≤ ∑ j ∈ Finset.range (Nat.log 2 (n - 1) + 1), (2 : ℝ) ^ j := by
          have := sum_ite_pow_le (fun j => (2 : ℝ) ^ j) (fun j => by positivity) L (n - 1)
          exact this
      _ ≤ 2 * 2 ^ Nat.log 2 (n - 1) := sum_pow_two_le _
      _ ≤ 2 * n := by
          have : 2 ^ Nat.log 2 (n - 1) ≤ n := by
            rcases Nat.eq_zero_or_pos (n - 1) with h | h
            · rw [h]; simp; omega
            · have := Nat.pow_log_le_self 2 (show n - 1 ≠ 0 by omega); omega
          have : ((2 : ℝ) ^ Nat.log 2 (n - 1)) ≤ n := by exact_mod_cast this
          linarith
  have hsm : 1 ≤ Real.sqrt m := by
    rw [Real.one_le_sqrt]; exact_mod_cast hmpos
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have hA : 0 ≤ (n : ℝ) ^ ((1 : ℝ) / 3) := by positivity
  have hB : 0 ≤ (m : ℝ) ^ ((2 : ℝ) / 3) := by positivity
  have hS : 0 ≤ Real.sqrt m := Real.sqrt_nonneg _
  have e1 : M * ((n : ℝ) ^ ((1 : ℝ) / 3) * ∑ j ∈ Finset.range (L + 1), ((2 : ℝ) ^ j) ^ ((2 : ℝ) / 3) +
        n * ∑ j ∈ Finset.range (L + 1), Real.sqrt ((2 : ℝ) ^ j)) ≤
      M * ((n : ℝ) ^ ((1 : ℝ) / 3) * (3 * (m : ℝ) ^ ((2 : ℝ) / 3)) + n * (4 * Real.sqrt m)) := by
    apply mul_le_mul_of_nonneg_left _ hM
    have := mul_le_mul_of_nonneg_left h1 hA
    have := mul_le_mul_of_nonneg_left h2 hn0
    linarith
  have e2 : (2 : ℝ) * n ≤ 2 * (n * Real.sqrt m) := by nlinarith
  calc _ ≤ M * ((n : ℝ) ^ ((1 : ℝ) / 3) * (3 * (m : ℝ) ^ ((2 : ℝ) / 3)) + n * (4 * Real.sqrt m)) +
        2 * (n * Real.sqrt m) := by linarith
    _ ≤ _ := by
        rw [hMdef]
        have hAB : 0 ≤ (n : ℝ) ^ ((1 : ℝ) / 3) * (m : ℝ) ^ ((2 : ℝ) / 3) := by positivity
        have hnS : 0 ≤ (n : ℝ) * Real.sqrt m := by positivity
        rw [← hMdef]
        nlinarith


/-! ### Memory -/

lemma card_eq_two_pow_memBits (M : Machine n) :
    (Fintype.card M.State : ℝ) = 2 ^ M.memBits := by
  have : (0 : ℝ) < Fintype.card M.State := by
    have : Nonempty M.State := by
      obtain ⟨s, -⟩ := M.init.support_nonempty
      exact ⟨s⟩
    exact_mod_cast Fintype.card_pos
  rw [Machine.memBits, Real.rpow_logb (by norm_num) (by norm_num) this]

/-- **Memory**: the doubling machine uses at most `max C 0 · log(nT)^k + 2 log₂(T+1)` bits. -/
theorem anyM_memBits_le (F : Family) {C : ℝ} {k : ℕ} (hmem : MemoryBound F C k)
    (T : ℕ) (hT : 1 ≤ T) :
    (anyM F n T).memBits ≤ max C 0 * Real.log (n * T) ^ k + 2 * Real.logb 2 (T + 1) := by
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.2 (NeZero.ne n)
  set X := max C 0 * Real.log (n * T) ^ k with hX
  have hX0 : 0 ≤ X := by have := log_mul_nonneg n T hn1 hT; positivity
  set r := Nat.log 2 T
  have hE : ∀ j ≤ r, (Fintype.card (epochM F n j).State : ℝ) ≤ 2 ^ X := by
    intro j hj
    have h2j : 2 ^ j ≤ T := le_trans (Nat.pow_le_pow_right (by norm_num) hj)
      (Nat.pow_log_le_self 2 (by omega))
    rw [card_eq_two_pow_memBits]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    unfold epochM
    split_ifs with h
    · refine (hmem n (2 ^ j) hn1 h).trans ?_
      push_cast
      have hl0 : 0 ≤ Real.log (n * (2 : ℝ) ^ j) := by
        have := log_mul_nonneg n (2 ^ j) hn1 (Nat.one_le_two_pow); push_cast at this; exact this
      have hl : Real.log (n * (2 : ℝ) ^ j) ≤ Real.log (n * T) := by
        apply Real.log_le_log (by positivity)
        have : ((2 : ℝ) ^ j) ≤ T := by exact_mod_cast h2j
        have : (0 : ℝ) ≤ n := by positivity
        nlinarith
      have hp := pow_le_pow_left₀ hl0 hl k
      have : C * Real.log (n * (2 : ℝ) ^ j) ^ k ≤ max C 0 * Real.log (n * (2 : ℝ) ^ j) ^ k :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      have : max C 0 * Real.log (n * (2 : ℝ) ^ j) ^ k ≤ max C 0 * Real.log (n * T) ^ k :=
        mul_le_mul_of_nonneg_left hp (le_max_right _ _)
      linarith
    · have : (armZero n).memBits = 0 := by
        show Real.logb 2 (Fintype.card Unit) = 0
        simp
      rw [this]; exact hX0
  have hcard : (Fintype.card (chain (epochM F n) (fun i => 2 ^ i) r 0).State : ℝ) ≤
      ((r : ℝ) + 1) * 2 ^ X := by
    rw [card_chain]
    push_cast
    calc ∑ j ∈ Finset.range (r + 1), (Fintype.card (epochM F n (0 + j)).State : ℝ)
        ≤ ∑ _j ∈ Finset.range (r + 1), (2 : ℝ) ^ X :=
          Finset.sum_le_sum fun j hj => by
            rw [zero_add]; exact hE j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
      _ = _ := by simp
  have hr : (r : ℝ) + 1 ≤ T + 1 := by
    have := Nat.log_le_self 2 T
    exact_mod_cast (by omega : r + 1 ≤ T + 1)
  have hpos : (0 : ℝ) < Fintype.card (chain (epochM F n) (fun i => 2 ^ i) r 0).State := by
    have : Nonempty (chain (epochM F n) (fun i => 2 ^ i) r 0).State := by
      obtain ⟨s, -⟩ := (chain (epochM F n) (fun i => 2 ^ i) r 0).init.support_nonempty
      exact ⟨s⟩
    exact_mod_cast Fintype.card_pos
  unfold anyM
  rw [Machine.memBits_withClock, Machine.memBits]
  have : Real.logb 2 (Fintype.card (chain (epochM F n) (fun i => 2 ^ i) r 0).State) ≤
      Real.logb 2 ((T : ℝ) + 1) + X := by
    calc _ ≤ Real.logb 2 (((r : ℝ) + 1) * 2 ^ X) :=
          Real.logb_le_logb_of_le (by norm_num) hpos hcard
      _ = Real.logb 2 ((r : ℝ) + 1) + X := by
          rw [Real.logb_mul (by positivity) (by positivity), Real.logb_rpow (by norm_num) (by norm_num)]
      _ ≤ _ := by
          have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hr
          linarith
  linarith

/-! ### Subsampled play (P0055) -/

/-- **Subsampled anytime machine**: playing every round and updating with probability `γ`,
`regret ≤ K·(n^{1/3} T^{2/3} γ^{-1/3} + n √(T/γ))` with `K = 4·max C' 0·log(nT)^k' + 2`. -/
theorem regret_Sub_anyM_le (F : Family) {C' : ℝ} {k' : ℕ} (hreg : RegretBound F (rate C' k'))
    (T : ℕ) (hT : 1 ≤ T) {γ : ℝ} (hγ : 0 < γ) (h1 : γ ≤ 1) (ℓ : LossSeq n) :
    regret (Pool.P0055.Sub (anyM F n T) γ hγ.le h1) ℓ T ≤
      (4 * max C' 0 * Real.log (n * T) ^ k' + 2) *
        ((n : ℝ) ^ ((1 : ℝ) / 3) * (T : ℝ) ^ ((2 : ℝ) / 3) * γ ^ (-(1 : ℝ) / 3) +
          n * Real.sqrt (T / γ)) := by
  set K := 4 * max C' 0 * Real.log (n * T) ^ k' + 2 with hK
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.2 (NeZero.ne n)
  have hK0 : 0 ≤ K := by have := log_mul_nonneg n T hn1 hT; positivity
  have h := Pool.P0055.regret_Sub_le (anyM F n T) (anyM_isHomogeneous F T) hγ h1 ℓ T
    (fun m => K * ((n : ℝ) ^ ((1 : ℝ) / 3) * (m : ℝ) ^ ((2 : ℝ) / 3) + n * Real.sqrt m))
    (fun ℓ' m hm => anyM_regret_le F hreg T hT ℓ' m hm)
  refine h.trans ?_
  have hw : ∀ F' : Fin T → Bool, 0 ≤ Pool.P0055.wt γ F' := fun F' => Pool.P0055.wt_nonneg hγ.le h1 F'
  have hw1 := Pool.P0055.sum_wt γ T
  have hwc := Pool.P0055.sum_wt_cnt γ T
  set c : (Fin T → Bool) → ℝ := fun F' => (Pool.P0055.cnt (Pool.P0055.ext F') T : ℝ)
  have hc : ∀ F' ∈ (Finset.univ : Finset (Fin T → Bool)), c F' ∈ Set.Ici (0 : ℝ) :=
    fun F' _ => by simp [c]
  have j1 := (Real.concaveOn_rpow (p := (2 : ℝ) / 3) (by norm_num) (by norm_num)).le_map_sum
    (t := Finset.univ) (w := fun F' => Pool.P0055.wt γ F') (p := c)
    (fun F' _ => hw F') hw1 hc
  have j2 := (Real.strictConcaveOn_sqrt.concaveOn).le_map_sum
    (t := Finset.univ) (w := fun F' => Pool.P0055.wt γ F') (p := c)
    (fun F' _ => hw F') hw1 hc
  simp only [smul_eq_mul] at j1 j2
  have hsum : ∑ F' : Fin T → Bool, Pool.P0055.wt γ F' * c F' = γ * T := hwc
  rw [hsum] at j1 j2
  -- distribute
  have hexp : ∑ F' : Fin T → Bool, Pool.P0055.wt γ F' *
        (K * ((n : ℝ) ^ ((1 : ℝ) / 3) * (c F') ^ ((2 : ℝ) / 3) + n * Real.sqrt (c F'))) =
      K * ((n : ℝ) ^ ((1 : ℝ) / 3) * ∑ F' : Fin T → Bool, Pool.P0055.wt γ F' * (c F') ^ ((2 : ℝ) / 3) +
        n * ∑ F' : Fin T → Bool, Pool.P0055.wt γ F' * Real.sqrt (c F')) := by
    simp only [Finset.mul_sum, mul_add, Finset.sum_add_distrib]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
  have hexp' : ∑ F' : Fin T → Bool, Pool.P0055.wt γ F' *
        (K * ((n : ℝ) ^ ((1 : ℝ) / 3) * ((Pool.P0055.cnt (Pool.P0055.ext F') T : ℕ) : ℝ) ^ ((2 : ℝ) / 3) +
          n * Real.sqrt ((Pool.P0055.cnt (Pool.P0055.ext F') T : ℕ) : ℝ))) =
      K * ((n : ℝ) ^ ((1 : ℝ) / 3) * ∑ F' : Fin T → Bool, Pool.P0055.wt γ F' * (c F') ^ ((2 : ℝ) / 3) +
        n * ∑ F' : Fin T → Bool, Pool.P0055.wt γ F' * Real.sqrt (c F')) := hexp
  rw [hexp']
  have hA : 0 ≤ (n : ℝ) ^ ((1 : ℝ) / 3) := by positivity
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have hb : K * ((n : ℝ) ^ ((1 : ℝ) / 3) * ∑ F' : Fin T → Bool, Pool.P0055.wt γ F' * (c F') ^ ((2 : ℝ) / 3) +
        n * ∑ F' : Fin T → Bool, Pool.P0055.wt γ F' * Real.sqrt (c F')) ≤
      K * ((n : ℝ) ^ ((1 : ℝ) / 3) * (γ * T) ^ ((2 : ℝ) / 3) + n * Real.sqrt (γ * T)) := by
    apply mul_le_mul_of_nonneg_left _ hK0
    have := mul_le_mul_of_nonneg_left j1 hA
    have := mul_le_mul_of_nonneg_left j2 hn0
    linarith
  have hγ' : (1 / γ) * ((γ * T) ^ ((2 : ℝ) / 3)) = (T : ℝ) ^ ((2 : ℝ) / 3) * γ ^ (-(1 : ℝ) / 3) := by
    rw [Real.mul_rpow hγ.le (by positivity)]
    have : γ ^ (-(1 : ℝ) / 3) = (1 / γ) * γ ^ ((2 : ℝ) / 3) := by
      rw [show (-(1 : ℝ) / 3) = -1 + 2 / 3 by norm_num, Real.rpow_add hγ, Real.rpow_neg_one]
      ring
    rw [this]; ring
  have hγ'' : (1 / γ) * Real.sqrt (γ * T) = Real.sqrt (T / γ) := by
    rw [show (T : ℝ) / γ = (γ * T) / γ ^ 2 by field_simp, Real.sqrt_div' _ (by positivity),
      Real.sqrt_sq hγ.le]
    ring
  calc (1 / γ) * (K * ((n : ℝ) ^ ((1 : ℝ) / 3) * ∑ F' : Fin T → Bool, Pool.P0055.wt γ F' * (c F') ^ ((2 : ℝ) / 3) +
        n * ∑ F' : Fin T → Bool, Pool.P0055.wt γ F' * Real.sqrt (c F')))
      ≤ (1 / γ) * (K * ((n : ℝ) ^ ((1 : ℝ) / 3) * (γ * T) ^ ((2 : ℝ) / 3) + n * Real.sqrt (γ * T))) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ = K * ((n : ℝ) ^ ((1 : ℝ) / 3) * ((1 / γ) * (γ * T) ^ ((2 : ℝ) / 3)) +
          n * ((1 / γ) * Real.sqrt (γ * T))) := by ring
    _ = _ := by rw [hγ', hγ'']; ring


end Pool.P0145

namespace Pool.P0145

open Pool.P0001

/-- **Unconditional anytime base learner** (from P0121's kernel-checked `SingleQueryRate`):
for all `1 ≤ n ≤ T` a homogeneous single-query machine with `Cm·log(nT)^km + 2 log₂(T+1)` bits whose
regret is `≤ (Cr·log(nT)^kr + 2)·(n^{1/3} m^{2/3} + n√m)` at **every** horizon `m ≤ T`, and whose
P0055-subsampled version (update with probability `γ`) has regret
`≤ (Cr·log(nT)^kr + 2)·(n^{1/3} T^{2/3} γ^{-1/3} + n √(T/γ))` over `T` rounds. -/
theorem anytimeBase : ∃ (Cm Cr : ℝ) (km kr : ℕ), 0 ≤ Cm ∧ 0 ≤ Cr ∧
    ∀ n T : ℕ, 1 ≤ n → n ≤ T → ∃ M : Machine n, M.IsHomogeneous ∧
      M.memBits ≤ Cm * Real.log (n * T) ^ km + 2 * Real.logb 2 (T + 1) ∧
      (∀ (ℓ : LossSeq n) (m : ℕ), m ≤ T → regret M ℓ m ≤
        (Cr * Real.log (n * T) ^ kr + 2) *
          ((n : ℝ) ^ ((1 : ℝ) / 3) * (m : ℝ) ^ ((2 : ℝ) / 3) + n * Real.sqrt m)) ∧
      (∀ (γ : ℝ) (hγ : 0 < γ) (h1 : γ ≤ 1) (ℓ : LossSeq n),
        regret (Pool.P0055.Sub M γ hγ.le h1) ℓ T ≤
          (Cr * Real.log (n * T) ^ kr + 2) *
            ((n : ℝ) ^ ((1 : ℝ) / 3) * (T : ℝ) ^ ((2 : ℝ) / 3) * γ ^ (-(1 : ℝ) / 3) +
              n * Real.sqrt (T / γ))) := by
  obtain ⟨F, -, ⟨C, k, hmem⟩, C', k', hreg⟩ := Pool.P0121.TClaim.singleQueryRate
  refine ⟨max C 0, 4 * max C' 0, k, k', le_max_right _ _, by positivity, ?_⟩
  intro n T hn hnT
  haveI : NeZero n := ⟨by omega⟩
  have hT : 1 ≤ T := le_trans hn hnT
  have hreg' : RegretBound F (rate C' k') := hreg
  refine ⟨anyM F n T, anyM_isHomogeneous F T, anyM_memBits_le F hmem T hT, ?_, ?_⟩
  · intro ℓ m hm
    have := anyM_regret_le F hreg' T hT ℓ m hm
    simpa [mul_assoc] using this
  · intro γ hγ h1 ℓ
    have := regret_Sub_anyM_le F hreg' T hT hγ h1 ℓ
    simpa [mul_assoc] using this

end Pool.P0145
