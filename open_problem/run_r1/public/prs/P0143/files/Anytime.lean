import Pool.P0069.Restart
import Pool.P0121.Proof
import Pool.P0001.Tests

/-!
# Anytime single-query BASE with polylog memory (P0136 step S3)

* `padZ`, `regret_padZ`, `regret_prefix_le`: for any P0001 machine, the regret over a prefix of
  `m ≤ T` rounds equals the regret over `T` rounds on the zero-padded sequence; hence a
  fixed-horizon bound holds on every prefix.
* `regret_Sub_le_concave`: P0055's subsampled play at rate `γ` with a CONCAVE anytime bound `f`
  (Jensen over the Binomial count): `regret (Sub A γ) ℓ T ≤ f (γ T) / γ`;
  `concaveOn_profile`: `a·x^{2/3} + b·√x` is concave on `[0, ∞)` for `a, b ≥ 0`.
* `regret_one`: with one arm every machine has regret `0`.
* `dblM F n T`: doubling epochs `2^0, 2^1, …, 2^{⌊log₂ T⌋}` (P0069's `chain`), epoch `j` running the
  family's horizon-`2^j` machine when `n ≤ 2^j` (a constant machine otherwise), with a clock;
  a constant machine when `n = 1`. `dblM_isHomogeneous`, `dblM_memBits`, `dblM_regret`.
* `AnytimeRate` and `anytimeRate_of_blockRate : P0021.BlockRate → AnytimeRate`; unconditional
  `anytimeRate` from P0121's `singleQueryRate`: homogeneous machines with polylog bits and regret
  `≤ C' (n^{1/3} m^{2/3} + n √m) log(nT)^k'` on EVERY prefix `m ≤ T`, and the subsampled version
  `regret (Sub (G n T) γ) ℓ T ≤ C' (n^{1/3} (γT)^{2/3} + n √(γT)) log(nT)^k' / γ`.
  The doubling costs one extra `log(nT)` factor (crude count of epochs).
-/

open scoped ENNReal

namespace Pool.P0143

open Pool.P0001

variable {n : ℕ}

/-! ### Prefix regret by zero padding -/

/-- `ℓ` on the rounds `t < m`, all losses `0` afterwards. -/
def padZ (ℓ : LossSeq n) (m : ℕ) : LossSeq n := fun t => if t < m then ℓ t else fun _ => false

lemma expLoss_padZ_lt (M : Machine n) (ℓ : LossSeq n) {m t : ℕ} (ht : t < m) :
    M.expLoss (padZ ℓ m) t = M.expLoss ℓ t := by
  have hsd : M.stateDist (padZ ℓ m) t = M.stateDist ℓ t :=
    Pool.P0055.stateDist_congr M t fun k hk => by simp [padZ, show k < m by omega]
  simp only [Machine.expLoss, Machine.armDist, hsd, padZ, ht, ite_true]

lemma expLoss_padZ_ge (M : Machine n) (ℓ : LossSeq n) {m t : ℕ} (ht : m ≤ t) :
    M.expLoss (padZ ℓ m) t = 0 := by
  simp [Machine.expLoss, padZ, show ¬ t < m by omega]

lemma cumLoss_padZ (ℓ : LossSeq n) {m T : ℕ} (h : m ≤ T) (i : Fin n) :
    cumLoss (padZ ℓ m) T i = cumLoss ℓ m i := by
  obtain ⟨d, rfl⟩ : ∃ d, T = m + d := ⟨T - m, by omega⟩
  unfold cumLoss
  rw [Finset.sum_range_add]
  have h1 : ∑ x ∈ Finset.range d, (((padZ ℓ m) (m + x) i).toNat : ℝ) = 0 :=
    Finset.sum_eq_zero fun x _ => by simp [padZ]
  rw [h1, add_zero]
  exact Finset.sum_congr rfl fun t ht => by
    simp [padZ, Finset.mem_range.1 ht]

/-- The regret over the first `m` rounds is the regret over `T ≥ m` rounds of the zero-padded
sequence. -/
theorem regret_padZ (M : Machine n) (ℓ : LossSeq n) {m T : ℕ} (h : m ≤ T) :
    regret M ℓ m = regret M (padZ ℓ m) T := by
  obtain ⟨d, rfl⟩ : ∃ d, T = m + d := ⟨T - m, by omega⟩
  unfold regret
  rw [Finset.sum_range_add]
  have h1 : ∑ x ∈ Finset.range d, M.expLoss (padZ ℓ m) (m + x) = 0 :=
    Finset.sum_eq_zero fun x _ => expLoss_padZ_ge M ℓ (by omega)
  have h2 : ∑ x ∈ Finset.range m, M.expLoss (padZ ℓ m) x = ∑ x ∈ Finset.range m, M.expLoss ℓ x :=
    Finset.sum_congr rfl fun t ht => expLoss_padZ_lt M ℓ (Finset.mem_range.1 ht)
  have h3 : bestLoss (padZ ℓ m) (m + d) = bestLoss ℓ m := by
    unfold bestLoss
    congr 1
    funext i
    exact cumLoss_padZ ℓ (by omega) i
  rw [h1, h2, h3, add_zero]

/-- A fixed-horizon regret bound holds on every prefix. -/
theorem regret_prefix_le (M : Machine n) {T : ℕ} {r : ℝ} (hR : ∀ ℓ : LossSeq n, regret M ℓ T ≤ r)
    (ℓ : LossSeq n) {m : ℕ} (hm : m ≤ T) : regret M ℓ m ≤ r := by
  rw [regret_padZ M ℓ hm]; exact hR _

/-! ### Subsampled play with a concave anytime bound (Jensen) -/

theorem regret_Sub_le_concave [NeZero n] (A : Machine n) (hA : A.IsHomogeneous) {γ : ℝ}
    (hγ : 0 < γ) (h1 : γ ≤ 1) (ℓ : LossSeq n) (T : ℕ) {f : ℝ → ℝ}
    (hf : ConcaveOn ℝ (Set.Ici 0) f)
    (hR : ∀ (ℓ' : LossSeq n) m, m ≤ T → regret A ℓ' m ≤ f m) :
    regret (Pool.P0055.Sub A γ hγ.le h1) ℓ T ≤ f (γ * T) / γ := by
  have h := Pool.P0055.regret_Sub_le A hA hγ h1 ℓ T (fun m => f m) hR
  have hw : ∀ F ∈ (Finset.univ : Finset (Fin T → Bool)), 0 ≤ Pool.P0055.wt γ F :=
    fun F _ => Pool.P0055.wt_nonneg hγ.le h1 F
  have hJ := hf.le_map_sum (t := Finset.univ) (w := fun F => Pool.P0055.wt γ F)
    (p := fun F => ((Pool.P0055.cnt (Pool.P0055.ext F) T : ℕ) : ℝ)) hw
    (Pool.P0055.sum_wt γ T) (fun F _ => Set.mem_Ici.2 (Nat.cast_nonneg _))
  simp only [smul_eq_mul, Pool.P0055.sum_wt_cnt] at hJ
  calc regret (Pool.P0055.Sub A γ hγ.le h1) ℓ T
      ≤ 1 / γ * ∑ F : Fin T → Bool, Pool.P0055.wt γ F * f (Pool.P0055.cnt (Pool.P0055.ext F) T) := h
    _ ≤ 1 / γ * f (γ * T) := mul_le_mul_of_nonneg_left hJ (by positivity)
    _ = f (γ * T) / γ := by ring

/-- The concave profile `a·x^{2/3} + b·√x` (`a, b ≥ 0`). -/
lemma concaveOn_profile {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ConcaveOn ℝ (Set.Ici 0) fun x : ℝ => a * x ^ ((2 : ℝ) / 3) + b * Real.sqrt x := by
  have h1 : ConcaveOn ℝ (Set.Ici 0) fun x : ℝ => x ^ ((2 : ℝ) / 3) :=
    Real.concaveOn_rpow (by norm_num) (by norm_num)
  have h2 : ConcaveOn ℝ (Set.Ici 0) fun x : ℝ => Real.sqrt x := Real.strictConcaveOn_sqrt.concaveOn
  exact (h1.smul ha).add (h2.smul hb)


/-! ### One arm: zero regret -/

theorem regret_one (M : Machine 1) (ℓ : LossSeq 1) (T : ℕ) : regret M ℓ T = 0 := by
  have hE : ∀ t, M.expLoss ℓ t = ((ℓ t 0).toNat : ℝ) := by
    intro t
    have h1 := Pool.P0055.sum_toReal_pmf (M.armDist ℓ t)
    rw [Fin.sum_univ_one] at h1
    rw [Machine.expLoss, Fin.sum_univ_one, h1, one_mul]
  have hB : bestLoss ℓ T = cumLoss ℓ T 0 := by
    unfold bestLoss; exact ciInf_unique
  rw [regret, hB, cumLoss]
  simp only [hE, sub_self]

/-! ### The doubling family -/

open Pool.P0069

/-- The rate function of P0021's `BlockRate`. -/
noncomputable def rateR (C' : ℝ) (k' : ℕ) (n T : ℕ) : ℝ :=
  C' * ((n : ℝ) ^ ((1 : ℝ) / 3) * (T : ℝ) ^ ((2 : ℝ) / 3) + n * Real.sqrt T) *
    Real.log (n * T) ^ k'

/-- Epoch `j` (length `2^j`): the family's machine for horizon `2^j` if `n ≤ 2^j`, otherwise a
constant machine. -/
noncomputable def epM (F : Family) (n : ℕ) (hn : 1 ≤ n) (j : ℕ) : Machine n :=
  if n ≤ 2 ^ j then F n (2 ^ j) hn else constMachine ⟨0, by omega⟩

/-- The anytime machine: doubling epochs `2^0, 2^1, …` (the last one, of index `log₂ T`, runs
forever), with a clock; a constant machine when `n = 1`. -/
noncomputable def dblM (F : Family) (n T : ℕ) (hn : 1 ≤ n) : Machine n :=
  if n = 1 then constMachine ⟨0, by omega⟩ else
    (chain (epM F n hn) (fun i => 2 ^ i) (Nat.log 2 T) 0).withClock T

lemma constMachine_isHomogeneous (a : Fin n) : (constMachine a).IsHomogeneous :=
  ⟨fun _ _ => rfl, fun _ _ _ _ => rfl⟩

lemma dblM_isHomogeneous (F : Family) (n T : ℕ) (hn : 1 ≤ n) : (dblM F n T hn).IsHomogeneous := by
  unfold dblM
  split_ifs
  · exact constMachine_isHomogeneous _
  · exact Machine.withClock_isHomogeneous _ _

/-- `log (n T) ≥ 1` once `n, T ≥ 2`. -/
lemma one_le_log {n T : ℕ} (hn : 2 ≤ n) (hT : 2 ≤ T) : 1 ≤ Real.log (n * T) := by
  have h4 : (4 : ℝ) ≤ n * T := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have : (2 : ℝ) ≤ T := by exact_mod_cast hT
    nlinarith
  have hl : Real.log 4 ≤ Real.log (n * T) := Real.log_le_log (by norm_num) h4
  have h2 := Real.log_two_gt_d9
  have : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  linarith

/-- `Nat.log 2 T + 1 ≤ 3 log (n T)` and `log₂ (T + 1) ≤ 3 log (n T)`, for `2 ≤ n ≤ T`. -/
lemma log_bounds {n T : ℕ} (hn : 2 ≤ n) (hnT : n ≤ T) :
    ((Nat.log 2 T : ℕ) : ℝ) + 1 ≤ 3 * Real.log (n * T) ∧
      Real.logb 2 ((T : ℝ) + 1) ≤ 3 * Real.log (n * T) := by
  have hT : 2 ≤ T := le_trans hn hnT
  have hL := one_le_log hn hT
  have h2 := Real.log_two_gt_d9
  have hTpos : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have hlogT : Real.log T ≤ Real.log (n * T) := by
    apply Real.log_le_log hTpos
    have : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    nlinarith
  have hlb : Real.logb 2 T ≤ 3 / 2 * Real.log (n * T) := by
    rw [Real.logb, div_le_iff₀ (by linarith)]
    have : 0 ≤ Real.log (n * T) := by linarith
    nlinarith
  constructor
  · have := Real.natLog_le_logb T 2
    push_cast at this
    linarith
  · have h2T : (T : ℝ) + 1 ≤ 2 * T := by
      have : (2 : ℝ) ≤ T := by exact_mod_cast hT
      linarith
    have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h2T
    rw [Real.logb_mul (by norm_num) hTpos.ne', Real.logb_self_eq_one (by norm_num)] at this
    linarith

theorem dblM_regret (F : Family) {C' : ℝ} {k' : ℕ} (hF : RegretBound F (rateR C' k'))
    {n T : ℕ} (hn : 1 ≤ n) (hnT : n ≤ T) (ℓ : LossSeq n) {m : ℕ} (hm : m ≤ T) :
    regret (dblM F n T hn) ℓ m ≤
      3 * (max C' 0 + 1) * ((n : ℝ) ^ ((1 : ℝ) / 3) * (m : ℝ) ^ ((2 : ℝ) / 3) + n * Real.sqrt m) *
        Real.log (n * T) ^ (k' + 1) := by
  have hLnn : 0 ≤ Real.log (n * T) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have : (1 : ℝ) ≤ T := by exact_mod_cast (le_trans hn hnT)
    nlinarith)
  have hRHS : 0 ≤ 3 * (max C' 0 + 1) * ((n : ℝ) ^ ((1 : ℝ) / 3) * (m : ℝ) ^ ((2 : ℝ) / 3) +
      n * Real.sqrt m) * Real.log (n * T) ^ (k' + 1) := by
    have : 0 ≤ max C' 0 := le_max_right _ _
    positivity
  by_cases h1 : n = 1
  · subst h1
    have : regret (dblM F 1 T hn) ℓ m = 0 := regret_one _ ℓ m
    rw [this]; exact hRHS
  have hn2 : 2 ≤ n := by omega
  haveI : NeZero n := ⟨by omega⟩
  rcases Nat.eq_zero_or_pos m with hm0 | hmpos
  · subst hm0; rw [regret_zero]; exact hRHS
  set L := Real.log (n * T) with hLdef
  have hT : 2 ≤ T := le_trans hn2 hnT
  have hL1 : 1 ≤ L := one_le_log hn2 hT
  unfold dblM
  rw [if_neg h1, regret_withClock_of_le _ _ _ _ (by omega)]
  set Cp := max C' 0 with hCp
  have hCp0 : 0 ≤ Cp := le_max_right _ _
  set b : ℕ → ℝ := fun j => if n ≤ 2 ^ j then max (rateR C' k' n (2 ^ j)) 0 else ((2 ^ j : ℕ) : ℝ)
    with hb
  have hb0 : ∀ j, 0 ≤ b j := by
    intro j; simp only [hb]; split_ifs
    · exact le_max_right _ _
    · positivity
  have hbb : ∀ j (ℓ : LossSeq n) m, m ≤ 2 ^ j → regret (epM F n hn j) ℓ m ≤ b j := by
    intro j ℓ m hm
    unfold epM
    by_cases h : n ≤ 2 ^ j
    · simp only [h, if_true, hb]
      exact (regret_prefix_le _ (fun ℓ => hF n (2 ^ j) hn h ℓ) ℓ hm).trans (le_max_left _ _)
    · simp only [h, if_false, hb]
      exact (regret_le _ ℓ m).trans (by exact_mod_cast hm)
  have hcov : m ≤ start (fun i => 2 ^ i) 0 (Nat.log 2 T + 1) := by
    have h1 := start_pow (Nat.log 2 T + 1)
    have h2 := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) T
    omega
  have hch := regret_chain_le (epM F n hn) (fun i => 2 ^ i) b hb0
    (fun j ℓ m hm => hbb j ℓ m hm) (Nat.log 2 T) 0 ℓ m hcov
  set X : ℝ := (n : ℝ) ^ ((1 : ℝ) / 3) * (m : ℝ) ^ ((2 : ℝ) / 3) + n * Real.sqrt m with hX
  have hX0 : 0 ≤ X := by positivity
  have hLk : 1 ≤ L ^ k' := one_le_pow₀ hL1
  have hnX : (n : ℝ) ≤ X := by
    have : (1 : ℝ) ≤ Real.sqrt m := by
      rw [Real.one_le_sqrt]; exact_mod_cast hmpos
    have : (n : ℝ) ≤ n * Real.sqrt m := le_mul_of_one_le_right (by positivity) this
    have : 0 ≤ (n : ℝ) ^ ((1 : ℝ) / 3) * (m : ℝ) ^ ((2 : ℝ) / 3) := by positivity
    linarith
  -- each charged epoch costs at most `Cp X L^k' + n`
  have hterm : ∀ j ∈ Finset.range (Nat.log 2 T + 1),
      (if start (fun i => 2 ^ i) 0 j < m then b (0 + j) else 0) ≤ Cp * X * L ^ k' + n := by
    intro j _
    have hBnn : 0 ≤ Cp * X * L ^ k' + n := by positivity
    split_ifs with hs
    · have hjm : 2 ^ j ≤ m := by have := start_pow j; omega
      simp only [zero_add, hb]
      split_ifs with hnj
      · apply max_le _ hBnn
        have hjT : (2 : ℝ) ^ j ≤ T := by exact_mod_cast le_trans hjm hm
        have hjm' : (2 : ℝ) ^ j ≤ m := by exact_mod_cast hjm
        have hnj' : (1 : ℝ) ≤ n * 2 ^ j := by
          have : (1 : ℝ) ≤ n := by exact_mod_cast hn
          have : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
          nlinarith
        have hlog0 : 0 ≤ Real.log (n * 2 ^ j) := Real.log_nonneg hnj'
        have hlog : Real.log (n * 2 ^ j) ≤ L :=
          Real.log_le_log (by linarith) (by nlinarith)
        have hXj : (n : ℝ) ^ ((1 : ℝ) / 3) * ((2 : ℝ) ^ j) ^ ((2 : ℝ) / 3) +
            n * Real.sqrt (2 ^ j) ≤ X := by
          rw [hX]
          gcongr
        have hXj0 : 0 ≤ (n : ℝ) ^ ((1 : ℝ) / 3) * ((2 : ℝ) ^ j) ^ ((2 : ℝ) / 3) +
            n * Real.sqrt (2 ^ j) := by positivity
        unfold rateR
        push_cast
        calc C' * ((n : ℝ) ^ ((1 : ℝ) / 3) * ((2 : ℝ) ^ j) ^ ((2 : ℝ) / 3) +
              n * Real.sqrt (2 ^ j)) * Real.log (n * 2 ^ j) ^ k'
            ≤ Cp * ((n : ℝ) ^ ((1 : ℝ) / 3) * ((2 : ℝ) ^ j) ^ ((2 : ℝ) / 3) +
              n * Real.sqrt (2 ^ j)) * Real.log (n * 2 ^ j) ^ k' := by
              gcongr; exact le_max_left _ _
          _ ≤ Cp * X * L ^ k' := by gcongr
          _ ≤ Cp * X * L ^ k' + n := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      · have : ((2 ^ j : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ^ j ≤ n)
        have : 0 ≤ Cp * X * L ^ k' := by positivity
        linarith
    · exact hBnn
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hlb := (log_bounds hn2 hnT).1
  rw [← hLdef] at hlb
  have hB : Cp * X * L ^ k' + n ≤ (Cp + 1) * X * L ^ k' := by
    have : (n : ℝ) ≤ X * L ^ k' := le_trans hnX (le_mul_of_one_le_right hX0 hLk)
    nlinarith
  calc regret (chain (epM F n hn) (fun i => 2 ^ i) (Nat.log 2 T) 0) ℓ m
      ≤ _ := hch
    _ ≤ ((Nat.log 2 T + 1 : ℕ) : ℝ) * (Cp * X * L ^ k' + n) := hsum
    _ ≤ (3 * L) * ((Cp + 1) * X * L ^ k') := by
        apply mul_le_mul _ hB (by positivity) (by positivity)
        push_cast; linarith
    _ = 3 * (Cp + 1) * X * L ^ (k' + 1) := by ring

theorem dblM_memBits (F : Family) {C : ℝ} {k : ℕ} (hF : MemoryBound F C k)
    {n T : ℕ} (hn : 1 ≤ n) (hnT : n ≤ T) :
    (dblM F n T hn).memBits ≤ (max C 0 + 6) * Real.log (n * T) ^ (k + 1) := by
  have hLnn : 0 ≤ Real.log (n * T) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have : (1 : ℝ) ≤ T := by exact_mod_cast (le_trans hn hnT)
    nlinarith)
  have hC0 : 0 ≤ max C 0 := le_max_right _ _
  by_cases h1 : n = 1
  · have : (dblM F n T hn).memBits = 0 := by
      unfold dblM Machine.memBits
      simp only [h1, if_true]
      have : Fintype.card (constMachine (⟨0, by omega⟩ : Fin n)).State = 1 :=
        Fintype.card_eq_one_iff.2 ⟨(), fun _ => rfl⟩
      rw [this, Nat.cast_one, Real.logb_one]
    rw [this]; positivity
  have hn2 : 2 ≤ n := by omega
  haveI : NeZero n := ⟨by omega⟩
  have hT : 2 ≤ T := le_trans hn2 hnT
  set L := Real.log (n * T) with hLdef
  have hL1 : 1 ≤ L := one_le_log hn2 hT
  set Cp := max C 0 with hCp
  set J := Nat.log 2 T with hJ
  -- each epoch machine has at most `2^(Cp L^k)` states
  have hcard : ∀ j ∈ Finset.range (J + 1),
      ((Fintype.card (epM F n hn (0 + j)).State : ℕ) : ℝ) ≤ (2 : ℝ) ^ (Cp * L ^ k) := by
    intro j hj
    have hjJ : j ≤ J := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have h2jT : 2 ^ j ≤ T := le_trans (Nat.pow_le_pow_right (by norm_num) hjJ)
      (Nat.pow_log_le_self 2 (by omega))
    rw [zero_add]
    unfold epM
    by_cases h : n ≤ 2 ^ j
    · simp only [h, if_true]
      have hm := hF n (2 ^ j) hn h
      have hpos : (0 : ℝ) < Fintype.card (F n (2 ^ j) hn).State := by
        have := (F n (2 ^ j) hn).init.support_nonempty
        obtain ⟨s, _⟩ := this
        exact_mod_cast Fintype.card_pos_iff.2 ⟨s⟩
      have hnj' : (1 : ℝ) ≤ n * 2 ^ j := by
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn
        have : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
        nlinarith
      have hlog0 : 0 ≤ Real.log (n * 2 ^ j) := Real.log_nonneg hnj'
      have hlog : Real.log (n * 2 ^ j) ≤ L := Real.log_le_log (by linarith) (by
        have : (2 : ℝ) ^ j ≤ T := by exact_mod_cast h2jT
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        nlinarith)
      have hmb : (F n (2 ^ j) hn).memBits ≤ Cp * L ^ k := by
        refine hm.trans ?_
        push_cast
        calc C * Real.log (n * 2 ^ j) ^ k ≤ Cp * Real.log (n * 2 ^ j) ^ k := by
              gcongr; exact le_max_left _ _
          _ ≤ Cp * L ^ k := by gcongr
      rw [← Real.rpow_logb (b := 2) (by norm_num) (by norm_num) hpos]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hmb
    · simp only [h, if_false]
      have : Fintype.card (constMachine (⟨0, by omega⟩ : Fin n)).State = 1 :=
        Fintype.card_eq_one_iff.2 ⟨(), fun _ => rfl⟩
      rw [this, Nat.cast_one]
      exact Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) (by positivity)
  have hchain : ((Fintype.card (chain (epM F n hn) (fun i => 2 ^ i) J 0).State : ℕ) : ℝ) ≤
      ((J : ℝ) + 1) * (2 : ℝ) ^ (Cp * L ^ k) := by
    rw [card_chain, Nat.cast_sum]
    refine (Finset.sum_le_sum hcard).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast; rfl
  have hbounds := log_bounds hn2 hnT
  rw [← hLdef] at hbounds
  unfold dblM
  rw [if_neg h1, Machine.memBits_withClock, Machine.memBits]
  have hJp : (0 : ℝ) < (J : ℝ) + 1 := by positivity
  have hpow : (0 : ℝ) < (2 : ℝ) ^ (Cp * L ^ k) := by positivity
  have hcpos : (0 : ℝ) < ((Fintype.card (chain (epM F n hn) (fun i => 2 ^ i) J 0).State : ℕ) : ℝ) := by
    have := (chain (epM F n hn) (fun i => 2 ^ i) J 0).init.support_nonempty
    obtain ⟨s, _⟩ := this
    exact_mod_cast Fintype.card_pos_iff.2 ⟨s⟩
  have hle := Real.logb_le_logb_of_le (b := 2) (by norm_num) hcpos hchain
  rw [Real.logb_mul hJp.ne' hpow.ne', Real.logb_rpow (by norm_num) (by norm_num)] at hle
  have hJ1 : Real.logb 2 ((J : ℝ) + 1) ≤ 3 * L := by
    have : (J : ℝ) + 1 ≤ (T : ℝ) + 1 := by
      have : J ≤ T := le_trans (Nat.log_le_self 2 T) le_rfl
      exact_mod_cast (by omega : J + 1 ≤ T + 1)
    exact (Real.logb_le_logb_of_le (by norm_num) hJp this).trans hbounds.2
  have hk1 : L ^ k ≤ L ^ (k + 1) := pow_le_pow_right₀ hL1 (Nat.le_succ k)
  have hk2 : L ≤ L ^ (k + 1) := by
    calc L = L ^ 1 := (pow_one L).symm
      _ ≤ L ^ (k + 1) := pow_le_pow_right₀ hL1 (by omega)
  nlinarith

/-! ### The statement -/

/-- Anytime single-query machines with polylogarithmic memory: for all `1 ≤ n ≤ T`, a homogeneous
machine whose regret over **every** prefix of `m ≤ T` rounds is
`≤ C' (n^{1/3} m^{2/3} + n √m) log(nT)^k'`; hence (P0055's subsampled play at rate `γ`, Jensen)
regret `≤ C' (n^{1/3} (γT)^{2/3} + n √(γT)) log(nT)^k' / γ` over `T` rounds. -/
def AnytimeRate : Prop :=
  ∃ G : Family, (∀ n T hn, (G n T hn).IsHomogeneous) ∧ (∃ (C : ℝ) (k : ℕ), MemoryBound G C k) ∧
    ∃ (C' : ℝ) (k' : ℕ), 0 ≤ C' ∧
      (∀ (n T : ℕ) (hn : 1 ≤ n), n ≤ T → ∀ (ℓ : LossSeq n) (m : ℕ), m ≤ T →
        regret (G n T hn) ℓ m ≤
          C' * ((n : ℝ) ^ ((1 : ℝ) / 3) * (m : ℝ) ^ ((2 : ℝ) / 3) + n * Real.sqrt m) *
            Real.log (n * T) ^ k') ∧
      (∀ (n T : ℕ) (hn : 1 ≤ n), n ≤ T → ∀ {γ : ℝ} (hγ : 0 < γ) (h1 : γ ≤ 1) (ℓ : LossSeq n),
        haveI : NeZero n := ⟨by omega⟩
        regret (Pool.P0055.Sub (G n T hn) γ hγ.le h1) ℓ T ≤
          C' * ((n : ℝ) ^ ((1 : ℝ) / 3) * (γ * T) ^ ((2 : ℝ) / 3) + n * Real.sqrt (γ * T)) *
            Real.log (n * T) ^ k' / γ)

theorem anytimeRate_of_blockRate (h : Pool.P0021.BlockRate) : AnytimeRate := by
  obtain ⟨F, -, ⟨C, k, hC⟩, ⟨C', k', hR⟩⟩ := h
  have hR' : RegretBound F (rateR C' k') := hR
  refine ⟨fun n T hn => dblM F n T hn, fun n T hn => dblM_isHomogeneous F n T hn,
    ⟨max C 0 + 6, k + 1, fun n T hn hnT => dblM_memBits F hC hn hnT⟩,
    3 * (max C' 0 + 1), k' + 1, by have := le_max_right C' 0; positivity,
    fun n T hn hnT ℓ m hm => dblM_regret F hR' hn hnT ℓ hm, ?_⟩
  intro n T hn hnT γ hγ h1 ℓ
  haveI : NeZero n := ⟨by omega⟩
  set c := 3 * (max C' 0 + 1) * Real.log (n * T) ^ (k' + 1) with hc
  have hLnn : 0 ≤ Real.log (n * T) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have : (1 : ℝ) ≤ T := by exact_mod_cast (le_trans hn hnT)
    nlinarith)
  have hc0 : 0 ≤ c := by have := le_max_right C' 0; positivity
  have hf := concaveOn_profile (a := c * (n : ℝ) ^ ((1 : ℝ) / 3)) (b := c * n)
    (by positivity) (by positivity)
  have hS := regret_Sub_le_concave (dblM F n T hn) (dblM_isHomogeneous F n T hn) hγ h1 ℓ T hf
    (fun ℓ' m hm => by
      have := dblM_regret F hR' hn hnT ℓ' hm
      calc regret (dblM F n T hn) ℓ' m ≤ _ := this
        _ = _ := by rw [hc]; ring)
  calc regret (Pool.P0055.Sub (dblM F n T hn) γ hγ.le h1) ℓ T ≤ _ := hS
    _ = _ := by rw [hc]; ring

/-- **Anytime BASE** (P0136 step S3), unconditional: from P0121's single-query rate. -/
theorem anytimeRate : AnytimeRate := anytimeRate_of_blockRate Pool.P0121.TClaim.singleQueryRate

end Pool.P0143
