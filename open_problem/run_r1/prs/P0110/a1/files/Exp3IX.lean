import Pool.P0047.IX
import Pool.P0009.Hedge
import Pool.P0016.Machine

/-!
# EXP3-IX with grid-rounded integer counters, as a P0001 machine: high-probability regret

**Machine** (`machine n η γ ε K R`, homogeneous). The state is one capped counter `c_j ∈ Fin (K+1)` per arm and a
capped counter `r ∈ Fin (R+1)` of realized loss.
* Play `p_j ∝ exp(−η ε c_j)`, with no explicit exploration.
* After pulling `a` and seeing `b`, add `incr = ⌊1/((p_a + γ) ε)⌋` to `c_a` if `b = 1` (nothing otherwise), and add
  `b` to `r`.
* `ε·c_j` is the implicit-exploration (IX) estimate of arm `j`'s cumulative loss, rounded **down** to the grid `ε`.
  The updates are deterministic, so the only randomness is the arm draw.

**Results** (no saturation needs `K ≥ T·⌊1/(γε)⌋` and `R ≥ T`):
* `Psi_step`, `inv_reach`, `pathwise`: on every reachable state at round `T`, for every arm `i`,
  `r − ε c_i ≤ log n/η + (γ + η/2) ε Σ_j c_j + T(1+γ)ε`.
* `stepExp_Zw_le`, `tail_Zw`: weighted IX concentration (Neu 2015, Lemma 1). For weights `0 ≤ w ≤ 1`,
  `P(Σ_j w_j (ε c_j − L_j(T)) ≥ log(1/δ)/(2γ)) ≤ δ`.
* **`regret_whp`**: `P(r − L_i(T) ≥ B) ≤ 2δ` with
  `B = log n/η + (γ + η/2)(Σ_j L_j(T) + log(1/δ)/(2γ)) + T(1+γ)ε + log(1/δ)/(2γ)`.
* `expect_counter`, `regret_le`: `E[r_T]` is the cumulative expected loss, so `regret ≤ B + 2δT` for `0 < δ ≤ 1`.
* `memBits_machine`: `n·log₂(K+1) + log₂(R+1)` bits.
* **`tuned_whp`** (`γ = √((1+log n)/(4nT))`, `η = 2γ`, `ε = 1/T`): with probability `≥ 1 − 2δ`,
  `r − L_i(T) < 2√((1+log n) n T) + 2 + log(1/δ)(1 + √(nT/(1+log n)))`.
-/

open Real Finset Pool.P0001 Pool.P0012 Pool.P0023
open scoped ENNReal

namespace Pool.P0110

variable {n K R : ℕ}

/-- State: one capped counter per arm (estimated loss / ε) and a capped counter of realized loss. -/
abbrev St (n K R : ℕ) := (Fin n → Fin (K + 1)) × Fin (R + 1)

/-- Exponential weight of arm `i`. -/
noncomputable def wt (η ε : ℝ) (s : St n K R) (i : Fin n) : ℝ := exp (-(η * ε) * ((s.1 i : ℕ) : ℝ))

/-- Total weight. -/
noncomputable def W (η ε : ℝ) (s : St n K R) : ℝ := ∑ i, wt η ε s i

/-- Play probability. -/
noncomputable def prob (η ε : ℝ) (s : St n K R) (i : Fin n) : ℝ := wt η ε s i / W η ε s

lemma wt_pos (η ε : ℝ) (s : St n K R) (i : Fin n) : 0 < wt η ε s i := exp_pos _

lemma W_pos [NeZero n] (η ε : ℝ) (s : St n K R) : 0 < W η ε s :=
  Finset.sum_pos (fun i _ => wt_pos η ε s i) Finset.univ_nonempty

lemma prob_pos [NeZero n] (η ε : ℝ) (s : St n K R) (i : Fin n) : 0 < prob η ε s i :=
  div_pos (wt_pos η ε s i) (W_pos η ε s)

lemma sum_prob [NeZero n] (η ε : ℝ) (s : St n K R) : ∑ i, prob η ε s i = 1 := by
  unfold prob; rw [← Finset.sum_div]; exact div_self (W_pos η ε s).ne'

lemma prob_le_one [NeZero n] (η ε : ℝ) (s : St n K R) (i : Fin n) : prob η ε s i ≤ 1 := by
  rw [← sum_prob η ε s]
  exact Finset.single_le_sum (fun j _ => (prob_pos η ε s j).le) (Finset.mem_univ i)

/-- The play law. -/
noncomputable def actPMF [NeZero n] (η ε : ℝ) (s : St n K R) : PMF (Fin n) :=
  PMF.ofFintype (fun i => ENNReal.ofReal (prob η ε s i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => (prob_pos η ε s i).le), sum_prob]; simp)

lemma actPMF_toReal [NeZero n] (η ε : ℝ) (s : St n K R) (i : Fin n) :
    (actPMF η ε s i).toReal = prob η ε s i := by
  simp [actPMF, ENNReal.toReal_ofReal (prob_pos η ε s i).le]

/-- The rounded IX increment (in units of `ε`): `⌊1/((p+γ)ε)⌋` after a loss, `0` otherwise. -/
noncomputable def incr (γ ε p : ℝ) (b : Bool) : ℕ := if b then ⌊1 / ((p + γ) * ε)⌋₊ else 0

/-- Saturating addition on `Fin (K+1)`. -/
def capAdd (K : ℕ) (c : Fin (K + 1)) (k : ℕ) : Fin (K + 1) := ⟨min (c + k) K, by omega⟩

/-- The deterministic update after pulling `a` and observing `b`. -/
noncomputable def step [NeZero n] (η γ ε : ℝ) (s : St n K R) (a : Fin n) (b : Bool) : St n K R :=
  (Function.update s.1 a (capAdd K (s.1 a) (incr γ ε (prob η ε s a) b)), capAdd R s.2 b.toNat)

/-- **The EXP3-IX machine** (homogeneous; deterministic updates). -/
@[reducible] noncomputable def machine (n : ℕ) [NeZero n] (η γ ε : ℝ) (K R : ℕ) : Machine n where
  State := St n K R
  init := PMF.pure (fun _ => 0, 0)
  act _ s := actPMF η ε s
  next _ s a b := PMF.pure (step η γ ε s a b)

/-! ### The potential -/

/-- `Ψ(s) = R + (1/η) log W − (γ + η/2) ε Σ_j c_j`. -/
noncomputable def Psi (η γ ε : ℝ) (s : St n K R) : ℝ :=
  ((s.2 : ℕ) : ℝ) + log (W η ε s) / η - (γ + η / 2) * ε * ∑ j, ((s.1 j : ℕ) : ℝ)

lemma incr_le (γ ε p : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (hp : 0 ≤ p) (b : Bool) :
    incr γ ε p b ≤ ⌊1 / (γ * ε)⌋₊ := by
  unfold incr
  split_ifs
  · apply Nat.floor_le_floor
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  · exact Nat.zero_le _

/-- One step of the potential when no counter saturates. -/
theorem Psi_step [NeZero n] {η γ ε : ℝ} (hη : 0 < η) (hγ : 0 < γ) (hε : 0 < ε)
    (s : St n K R) (a : Fin n) (b : Bool)
    (hK : (s.1 a : ℕ) + incr γ ε (prob η ε s a) b ≤ K) (hR : (s.2 : ℕ) + b.toNat ≤ R) :
    Psi η γ ε (step η γ ε s a b) ≤ Psi η γ ε s + (1 + γ) * ε := by
  set p := prob η ε s a with hp
  set k := incr γ ε p b with hk
  have hp0 : 0 < p := prob_pos η ε s a
  have hp1 : p ≤ 1 := prob_le_one η ε s a
  -- the new counters
  have hc' : ∀ j, (((step η γ ε s a b).1 j : ℕ) : ℝ) = ((s.1 j : ℕ) : ℝ) + if j = a then (k : ℝ) else 0 := by
    intro j
    by_cases hj : j = a
    · subst hj
      simp only [step, Function.update_self, capAdd]
      rw [Nat.min_eq_left hK]; push_cast; rfl
    · simp [step, hj]
  have hR' : (((step η γ ε s a b).2 : ℕ) : ℝ) = ((s.2 : ℕ) : ℝ) + (b.toNat : ℝ) := by
    simp [step, capAdd, min_eq_left hR]
  have hsum : ∑ j, (((step η γ ε s a b).1 j : ℕ) : ℝ) = ∑ j, ((s.1 j : ℕ) : ℝ) + k := by
    simp only [hc', Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hwt : ∀ j, wt η ε (step η γ ε s a b) j =
      wt η ε s j * (if j = a then exp (-(η * ε) * k) else 1) := by
    intro j
    unfold wt; rw [hc' j]
    split_ifs <;> simp [mul_add, exp_add]
  have hW : W η ε (step η γ ε s a b) = W η ε s * (1 - p * (1 - exp (-(η * ε) * k))) := by
    unfold W
    simp only [hwt]
    have : ∑ j, wt η ε s j * (if j = a then exp (-(η * ε) * k) else 1) =
        ∑ j, wt η ε s j - wt η ε s a * (1 - exp (-(η * ε) * k)) := by
      have e : ∀ j, wt η ε s j * (if j = a then exp (-(η * ε) * k) else 1) =
          wt η ε s j - (if j = a then wt η ε s a * (1 - exp (-(η * ε) * k)) else 0) := by
        intro j; split_ifs with h
        · subst h; ring
        · ring
      simp only [e, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [this, hp]; unfold prob W
    have hW0 : (∑ j, wt η ε s j) ≠ 0 := (W_pos η ε s).ne'
    field_simp
  -- log bound
  set x := η * ε * k with hx
  have hx0 : 0 ≤ x := by positivity
  have hWpos := W_pos η ε s
  have hfac_pos : 0 < 1 - p * (1 - exp (-(η * ε) * k)) := by
    have : exp (-(η * ε) * k) > 0 := exp_pos _
    nlinarith
  have hlog : log (W η ε (step η γ ε s a b)) - log (W η ε s) ≤ -p * (x - x ^ 2 / 2) := by
    rw [hW, log_mul hWpos.ne' hfac_pos.ne']
    have h1 := Real.log_le_sub_one_of_pos hfac_pos
    have h2 : exp (-(η * ε) * k) ≤ 1 - x + x ^ 2 / 2 := by
      have := Pool.P0009.exp_neg_le_quadratic hx0
      rw [hx]; simpa [neg_mul] using this
    nlinarith
  unfold Psi
  rw [hsum, hR']
  have hdiv : log (W η ε (step η γ ε s a b)) / η - log (W η ε s) / η ≤ -p * (x - x ^ 2 / 2) / η := by
    rw [← sub_div]; exact div_le_div_of_nonneg_right hlog hη.le
  have hxe : -p * (x - x ^ 2 / 2) / η = -p * (ε * k) + η / 2 * p * (ε * k) ^ 2 := by
    rw [hx]; field_simp; ring
  rw [hxe] at hdiv
  cases b with
  | false =>
    have hk0 : k = 0 := by simp [hk, incr]
    simp only [hk0, Nat.cast_zero, Bool.toNat_false] at hdiv ⊢
    nlinarith [mul_pos hγ hε]
  | true =>
    have hkdef : k = ⌊1 / ((p + γ) * ε)⌋₊ := by simp [hk, incr]
    set y := ε * k with hy
    have hpg : 0 < p + γ := by linarith
    have hfl1 : (k : ℝ) ≤ 1 / ((p + γ) * ε) := by
      rw [hkdef]; exact Nat.floor_le (by positivity)
    have hfl2 : 1 / ((p + γ) * ε) - 1 < (k : ℝ) := by
      rw [hkdef]; exact Nat.sub_one_lt_floor _
    have hy1 : (p + γ) * y ≤ 1 := by
      rw [hy]
      have := mul_le_mul_of_nonneg_left hfl1 (le_of_lt (mul_pos hpg hε))
      rw [mul_one_div_cancel (mul_pos hpg hε).ne'] at this
      nlinarith
    have hy2 : 1 - (p + γ) * ε < (p + γ) * y := by
      rw [hy]
      have := mul_lt_mul_of_pos_left hfl2 (mul_pos hpg hε)
      rw [mul_sub, mul_one_div_cancel (mul_pos hpg hε).ne'] at this
      nlinarith
    have hy0 : 0 ≤ y := by positivity
    have hpy : p * y ≤ 1 := by
      have e : (p + γ) * y = p * y + γ * y := by ring
      have := mul_nonneg hγ.le hy0
      linarith
    have hsq : η / 2 * p * y ^ 2 ≤ η / 2 * y := by
      have h4 : p * y ^ 2 ≤ y := by
        calc p * y ^ 2 = (p * y) * y := by ring
          _ ≤ 1 * y := mul_le_mul_of_nonneg_right hpy hy0
          _ = y := one_mul y
      calc η / 2 * p * y ^ 2 = η / 2 * (p * y ^ 2) := by ring
        _ ≤ η / 2 * y := mul_le_mul_of_nonneg_left h4 (by positivity)
    have h3 : (p + γ) * ε ≤ (1 + γ) * ε := mul_le_mul_of_nonneg_right (by linarith) hε.le
    have key : 1 - p * y + η / 2 * p * y ^ 2 - (γ + η / 2) * y ≤ (1 + γ) * ε := by
      have e1 : (p + γ) * y = p * y + γ * y := by ring
      linarith
    simp only [Bool.toNat_true, Nat.cast_one] at hdiv ⊢
    have e2 : (γ + η / 2) * ε * (∑ j, ((s.1 j : ℕ) : ℝ) + k) =
        (γ + η / 2) * ε * ∑ j, ((s.1 j : ℕ) : ℝ) + (γ + η / 2) * y := by rw [hy]; ring
    rw [e2]
    linarith


/-! ### Reachable states -/

lemma support_succ {n : ℕ} (M : Machine n) (ℓ : LossSeq n) (t : ℕ) (s' : M.State)
    (h : M.stateDist ℓ (t + 1) s' ≠ 0) :
    ∃ s a, M.stateDist ℓ t s ≠ 0 ∧ M.act t s a ≠ 0 ∧ M.next t s a (ℓ t a) s' ≠ 0 := by
  simp only [Machine.stateDist] at h
  rw [← PMF.mem_support_iff, PMF.mem_support_bind_iff] at h
  obtain ⟨s, hs, h2⟩ := h
  rw [PMF.mem_support_bind_iff] at h2
  obtain ⟨a, ha, h3⟩ := h2
  exact ⟨s, a, (PMF.mem_support_iff _ _).1 hs, (PMF.mem_support_iff _ _).1 ha, (PMF.mem_support_iff _ _).1 h3⟩

section Inv

variable [NeZero n] {η γ ε : ℝ} (hη : 0 < η) (hγ : 0 < γ) (hε : 0 < ε) {T : ℕ}

/-- Increment bound `M = ⌊1/(γε)⌋`. -/
noncomputable def Mb (γ ε : ℝ) : ℕ := ⌊1 / (γ * ε)⌋₊

/-- The invariant at round `t`: no saturation so far, and the potential bound. -/
def Inv (η γ ε : ℝ) (t : ℕ) (s : St n K R) : Prop :=
  (∀ j, ((s.1 j : ℕ)) ≤ t * Mb γ ε) ∧ ((s.2 : ℕ)) ≤ t ∧
    Psi η γ ε s ≤ log n / η + t * ((1 + γ) * ε)

lemma W_init (η ε : ℝ) : W η ε ((fun _ => 0, 0) : St n K R) = n := by
  simp [W, wt]

include hη hγ hε in
theorem inv_reach (hK : T * Mb γ ε ≤ K) (hR : T ≤ R) (ℓ : LossSeq n) :
    ∀ t, t ≤ T → ∀ s, (machine n η γ ε K R).stateDist ℓ t s ≠ 0 → Inv η γ ε t s := by
  intro t
  induction t with
  | zero =>
    intro _ s hs
    have : s = ((fun _ => 0, 0) : St n K R) :=
      (PMF.mem_support_pure_iff _ _).1 ((PMF.mem_support_iff _ _).2 hs)
    subst this
    refine ⟨fun j => by simp, by simp, ?_⟩
    simp [Psi, W_init]
  | succ t ih =>
    intro ht s' hs'
    obtain ⟨s, a, hs, -, hnext⟩ := support_succ _ ℓ t s' hs'
    have hss : s' = step η γ ε s a (ℓ t a) :=
      (PMF.mem_support_pure_iff _ _).1 ((PMF.mem_support_iff _ _).2 hnext)
    obtain ⟨hc, hr, hpsi⟩ := ih (by omega) s hs
    have hinc := incr_le γ ε (prob η ε s a) hγ hε (prob_pos η ε s a).le (ℓ t a)
    have hKa : (s.1 a : ℕ) + incr γ ε (prob η ε s a) (ℓ t a) ≤ K := by
      have := hc a
      have : (t + 1) * Mb γ ε ≤ T * Mb γ ε := Nat.mul_le_mul_right _ ht
      unfold Mb at *
      nlinarith
    have hRa : (s.2 : ℕ) + (ℓ t a).toNat ≤ R := by
      have : (ℓ t a).toNat ≤ 1 := by cases ℓ t a <;> simp
      omega
    subst hss
    refine ⟨fun j => ?_, ?_, ?_⟩
    · by_cases hj : j = a
      · subst hj
        simp only [step, Function.update_self, capAdd]
        rw [Nat.min_eq_left hKa]
        have := hc j
        unfold Mb at *
        nlinarith
      · simp only [step, Function.update_of_ne hj]
        have := hc j
        nlinarith
    · simp only [step, capAdd]
      rw [Nat.min_eq_left hRa]
      have : (ℓ t a).toNat ≤ 1 := by cases ℓ t a <;> simp
      omega
    · have := Psi_step hη hγ hε s a (ℓ t a) hKa hRa
      push_cast
      linarith

include hη hγ hε in
/-- **Pathwise regret inequality** on every reachable state at round `T`: the realized loss exceeds `ε · c_i`
(arm `i`'s rounded IX estimate) by at most `log n / η + (γ + η/2) ε Σ_j c_j + T (1 + γ) ε`. -/
theorem pathwise (hK : T * Mb γ ε ≤ K) (hR : T ≤ R) (ℓ : LossSeq n) (s : St n K R)
    (hs : (machine n η γ ε K R).stateDist ℓ T s ≠ 0) (i : Fin n) :
    ((s.2 : ℕ) : ℝ) - ε * ((s.1 i : ℕ) : ℝ) ≤
      log n / η + (γ + η / 2) * ε * ∑ j, ((s.1 j : ℕ) : ℝ) + T * ((1 + γ) * ε) := by
  obtain ⟨-, -, hpsi⟩ := inv_reach hη hγ hε hK hR ℓ T le_rfl s hs
  have hlogW : -(η * ε) * ((s.1 i : ℕ) : ℝ) ≤ log (W η ε s) := by
    have h1 : wt η ε s i ≤ W η ε s :=
      Finset.single_le_sum (fun j _ => (wt_pos η ε s j).le) (Finset.mem_univ i)
    have h2 := log_le_log (wt_pos η ε s i) h1
    simpa [wt, log_exp] using h2
  have h3 : -(ε * ((s.1 i : ℕ) : ℝ)) ≤ log (W η ε s) / η := by
    rw [le_div_iff₀ hη]; nlinarith
  unfold Psi at hpsi
  linarith


/-- Counters after a step without saturation. -/
lemma step_counter (s : St n K R) (a : Fin n) (b : Bool)
    (hK : (s.1 a : ℕ) + incr γ ε (prob η ε s a) b ≤ K) (j : Fin n) :
    (((step η γ ε s a b).1 j : ℕ) : ℝ) =
      ((s.1 j : ℕ) : ℝ) + if j = a then (incr γ ε (prob η ε s a) b : ℝ) else 0 := by
  by_cases hj : j = a
  · subst hj
    simp only [step, Function.update_self, capAdd, if_true]
    rw [Nat.min_eq_left hK]; push_cast; rfl
  · simp [step, hj]

/-- Convexity: `exp(w x) ≤ 1 + w (exp x − 1)` for `w ∈ [0, 1]`. -/
lemma exp_mix {w x : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) : exp (w * x) ≤ 1 + w * (exp x - 1) := by
  have h := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ x) (by linarith : 0 ≤ 1 - w) hw0
    (by ring : (1 - w) + w = 1)
  simp only [smul_eq_mul, mul_zero, zero_add, exp_zero, mul_one] at h
  linarith

/-- Weighted estimation error: `Σ_j w_j (ε c_j − L_j(t))`. -/
noncomputable def Zw (w : Fin n → ℝ) (ε : ℝ) (ℓ : LossSeq n) (t : ℕ) (s : St n K R) : ℝ :=
  ∑ j, w j * (ε * ((s.1 j : ℕ) : ℝ) - cumLoss ℓ t j)

lemma stepExp_machine (ℓ : LossSeq n) (t : ℕ) (s : St n K R) (f : St n K R → ℝ) :
    stepExp (machine n η γ ε K R) ℓ t s f = ∑ a, prob η ε s a * f (step η γ ε s a (ℓ t a)) := by
  unfold stepExp
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [show (machine n η γ ε K R).act t s a = actPMF η ε s a from rfl, actPMF_toReal]
  congr 1
  convert Pool.P0016.sum_pure_toReal (step η γ ε s a (ℓ t a)) f using 1

include hγ hε in
/-- One-step exponential supermartingale bound for the weighted error, at non-saturating states. -/
theorem stepExp_Zw_le (w : Fin n → ℝ) (hw0 : ∀ j, 0 ≤ w j) (hw1 : ∀ j, w j ≤ 1) (ℓ : LossSeq n) (t : ℕ)
    (s : St n K R) (hK : ∀ a b, (s.1 a : ℕ) + incr γ ε (prob η ε s a) b ≤ K) :
    stepExp (machine n η γ ε K R) ℓ t s (fun s' => exp (2 * γ * Zw w ε ℓ (t + 1) s')) ≤
      exp (2 * γ * Zw w ε ℓ t s) := by
  set S := ∑ j, w j * ((ℓ t j).toNat : ℝ) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => mul_nonneg (hw0 j) (by positivity)
  have hZ : ∀ a, Zw w ε ℓ (t + 1) (step η γ ε s a (ℓ t a)) =
      Zw w ε ℓ t s + w a * (ε * incr γ ε (prob η ε s a) (ℓ t a)) - S := by
    intro a
    unfold Zw
    simp only [step_counter s a (ℓ t a) (hK a (ℓ t a)), cumLoss, Finset.sum_range_succ]
    have e : ∀ j, w j * (ε * (((s.1 j : ℕ) : ℝ) +
        if j = a then (incr γ ε (prob η ε s a) (ℓ t a) : ℝ) else 0) -
        (∑ x ∈ Finset.range t, ((ℓ x j).toNat : ℝ) + ((ℓ t j).toNat : ℝ))) =
        (w j * (ε * ((s.1 j : ℕ) : ℝ) - ∑ x ∈ Finset.range t, ((ℓ x j).toNat : ℝ)) -
          w j * ((ℓ t j).toNat : ℝ)) +
        (if j = a then w a * (ε * incr γ ε (prob η ε s a) (ℓ t a)) else 0) := by
      intro j; split_ifs with h
      · subst h; ring
      · ring
    rw [Finset.sum_congr rfl (fun j _ => e j), Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ite_true, hS]
    ring
  have hper : ∀ a, prob η ε s a * exp (2 * γ * (w a * (ε * incr γ ε (prob η ε s a) (ℓ t a)))) ≤
      prob η ε s a + 2 * γ * (w a * ((ℓ t a).toNat : ℝ)) := by
    intro a
    set p := prob η ε s a
    have hp0 : 0 < p := prob_pos η ε s a
    have hmix := exp_mix (x := 2 * γ * (ε * incr γ ε p (ℓ t a))) (hw0 a) (hw1 a)
    rw [show 2 * γ * (w a * (ε * incr γ ε p (ℓ t a))) = w a * (2 * γ * (ε * incr γ ε p (ℓ t a))) by ring]
    cases hb : ℓ t a with
    | false =>
      simp only [incr, hb, Bool.false_eq_true, if_false, Nat.cast_zero, mul_zero, exp_zero,
        Bool.toNat_false, add_zero]
      linarith
    | true =>
      have hpg : 0 < p + γ := by linarith
      have hy : ε * (incr γ ε p true : ℝ) ≤ 1 / (p + γ) := by
        simp only [incr, if_true]
        have := Nat.floor_le (show (0 : ℝ) ≤ 1 / ((p + γ) * ε) by positivity)
        calc ε * (⌊1 / ((p + γ) * ε)⌋₊ : ℝ) ≤ ε * (1 / ((p + γ) * ε)) :=
              mul_le_mul_of_nonneg_left this hε.le
          _ = 1 / (p + γ) := by field_simp
      have hix := Pool.P0047.exp_ix_le (ℓ := 1) (by norm_num) le_rfl hp0 hγ
      have h1 : exp (2 * γ * (ε * (incr γ ε p true : ℝ))) ≤ 1 + 2 * γ * 1 / p := by
        refine le_trans (exp_le_exp.mpr ?_) hix
        have := mul_le_mul_of_nonneg_left hy (by positivity : (0 : ℝ) ≤ 2 * γ)
        calc 2 * γ * (ε * (incr γ ε p true : ℝ)) ≤ 2 * γ * (1 / (p + γ)) := this
          _ = 2 * γ * 1 / (p + γ) := by ring
      rw [hb] at hmix
      simp only [Bool.toNat_true, Nat.cast_one, mul_one]
      have h2 : 1 + w a * (exp (2 * γ * (ε * (incr γ ε p true : ℝ))) - 1) ≤ 1 + w a * (2 * γ / p) := by
        have : exp (2 * γ * (ε * (incr γ ε p true : ℝ))) - 1 ≤ 2 * γ / p := by
          have e : 2 * γ * 1 / p = 2 * γ / p := by ring
          linarith
        nlinarith [hw0 a]
      have h3 := mul_le_mul_of_nonneg_left (hmix.trans h2) hp0.le
      calc p * exp (w a * (2 * γ * (ε * (incr γ ε p true : ℝ))))
          ≤ p * (1 + w a * (2 * γ / p)) := h3
        _ = p + 2 * γ * w a := by field_simp
  rw [stepExp_machine]
  calc ∑ a, prob η ε s a * exp (2 * γ * Zw w ε ℓ (t + 1) (step η γ ε s a (ℓ t a)))
      = exp (2 * γ * Zw w ε ℓ t s) * exp (-(2 * γ * S)) *
          ∑ a, prob η ε s a * exp (2 * γ * (w a * (ε * incr γ ε (prob η ε s a) (ℓ t a)))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hZ a]
        rw [show 2 * γ * (Zw w ε ℓ t s + w a * (ε * incr γ ε (prob η ε s a) (ℓ t a)) - S) =
          2 * γ * Zw w ε ℓ t s + -(2 * γ * S) + 2 * γ * (w a * (ε * incr γ ε (prob η ε s a) (ℓ t a)))
          by ring, exp_add, exp_add]
        ring
    _ ≤ exp (2 * γ * Zw w ε ℓ t s) * exp (-(2 * γ * S)) * (1 + 2 * γ * S) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc ∑ a, prob η ε s a * exp (2 * γ * (w a * (ε * incr γ ε (prob η ε s a) (ℓ t a))))
            ≤ ∑ a, (prob η ε s a + 2 * γ * (w a * ((ℓ t a).toNat : ℝ))) := Finset.sum_le_sum fun a _ => hper a
          _ = 1 + 2 * γ * S := by
            rw [Finset.sum_add_distrib, sum_prob, ← Finset.mul_sum]
    _ ≤ exp (2 * γ * Zw w ε ℓ t s) * 1 := by
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
        have h1 := add_one_le_exp (2 * γ * S)
        calc exp (-(2 * γ * S)) * (1 + 2 * γ * S) ≤ exp (-(2 * γ * S)) * exp (2 * γ * S) :=
              mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le
          _ = 1 := by rw [← exp_add]; simp
    _ = exp (2 * γ * Zw w ε ℓ t s) := mul_one _


lemma Zw_init (w : Fin n → ℝ) (ℓ : LossSeq n) : Zw w ε ℓ 0 ((fun _ => 0, 0) : St n K R) = 0 := by
  simp [Zw, cumLoss]

include hη hγ hε in
/-- **Weighted IX tail** (`0 ≤ w ≤ 1`): `P(Σ_j w_j (ε c_j(T) − L_j(T)) ≥ log(1/δ)/(2γ)) ≤ δ`. -/
theorem tail_Zw (hK : T * Mb γ ε ≤ K) (hR : T ≤ R) (w : Fin n → ℝ) (hw0 : ∀ j, 0 ≤ w j)
    (hw1 : ∀ j, w j ≤ 1) (ℓ : LossSeq n) {δ : ℝ} (hδ : 0 < δ) :
    probGe (machine n η γ ε K R) ℓ T (Zw w ε ℓ T) (log (1 / δ) / (2 * γ)) ≤ δ := by
  set M := machine n η γ ε K R
  have hsup := expect_exp_le M ℓ (fun t s => Zw w ε ℓ t s) (2 * γ) T (fun t ht s hs => by
    obtain ⟨hc, -, -⟩ := inv_reach hη hγ hε hK hR ℓ t ht.le s hs
    refine stepExp_Zw_le hγ hε w hw0 hw1 ℓ t s (fun a b => ?_)
    have h1 := hc a
    have h2 := incr_le γ ε (prob η ε s a) hγ hε (prob_pos η ε s a).le b
    have h3 : (t + 1) * Mb γ ε ≤ T * Mb γ ε := Nat.mul_le_mul_right _ ht
    unfold Mb at *
    nlinarith)
  have h0 : expect M ℓ 0 (fun s => exp (2 * γ * Zw w ε ℓ 0 s)) = 1 := by
    unfold Pool.P0012.expect
    have := Pool.P0016.sum_pure_toReal (((fun _ => 0, 0)) : St n K R)
      (fun s => exp (2 * γ * Zw w ε ℓ 0 s))
    rw [Zw_init, mul_zero, exp_zero] at this
    exact this
  have hfac : expect M ℓ T (fun s => exp (2 * γ * (Zw w ε ℓ T s - log (1 / δ) / (2 * γ)))) =
      exp (-(log (1 / δ))) * expect M ℓ T (fun s => exp (2 * γ * Zw w ε ℓ T s)) := by
    unfold Pool.P0012.expect
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    dsimp only
    rw [show 2 * γ * (Zw w ε ℓ T s - log (1 / δ) / (2 * γ)) =
      -(log (1 / δ)) + 2 * γ * Zw w ε ℓ T s by field_simp; ring, exp_add]
    ring
  calc probGe M ℓ T (Zw w ε ℓ T) (log (1 / δ) / (2 * γ))
      ≤ expect M ℓ T (fun s => exp (2 * γ * (Zw w ε ℓ T s - log (1 / δ) / (2 * γ)))) :=
        probGe_le_expect_exp M ℓ T _ _ (by positivity)
    _ = exp (-(log (1 / δ))) * expect M ℓ T (fun s => exp (2 * γ * Zw w ε ℓ T s)) := hfac
    _ ≤ exp (-(log (1 / δ))) * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
        rw [← h0]; exact hsup
    _ = δ := by rw [mul_one, exp_neg, exp_log (by positivity)]; field_simp

include hη hγ hε in
/-- **High-probability regret of EXP3-IX.** For every arm `i` and `δ > 0`, with probability at least `1 − 2δ` the
realized loss after `T` rounds (the counter `s.2`) exceeds arm `i`'s loss by less than
`log n / η + (γ + η/2) (Σ_j L_j(T) + log(1/δ)/(2γ)) + T (1 + γ) ε + log(1/δ)/(2γ)`. -/
theorem regret_whp (hK : T * Mb γ ε ≤ K) (hR : T ≤ R) (ℓ : LossSeq n) (i : Fin n) {δ : ℝ} (hδ : 0 < δ) :
    probGe (machine n η γ ε K R) ℓ T (fun s => ((s.2 : ℕ) : ℝ) - cumLoss ℓ T i)
      (log n / η + (γ + η / 2) * (∑ j, cumLoss ℓ T j + log (1 / δ) / (2 * γ)) +
        T * ((1 + γ) * ε) + log (1 / δ) / (2 * γ)) ≤ 2 * δ := by
  set M := machine n η γ ε K R
  set c := log (1 / δ) / (2 * γ)
  set B := log n / η + (γ + η / 2) * (∑ j, cumLoss ℓ T j + c) + T * ((1 + γ) * ε) + c
  have h1 := tail_Zw hη hγ hε hK hR (fun _ => 1) (fun _ => zero_le_one) (fun _ => le_rfl) ℓ hδ
  have h2 := tail_Zw hη hγ hε hK hR (fun j => if j = i then 1 else 0)
    (fun j => by split_ifs <;> norm_num) (fun j => by split_ifs <;> norm_num) ℓ hδ
  have hpt : ∀ s, M.stateDist ℓ T s ≠ 0 →
      (if B ≤ ((s.2 : ℕ) : ℝ) - cumLoss ℓ T i then (1 : ℝ) else 0) ≤
        (if c ≤ Zw (fun _ => 1) ε ℓ T s then 1 else 0) +
          (if c ≤ Zw (fun j => if j = i then 1 else 0) ε ℓ T s then 1 else 0) := by
    intro s hs
    have hpath := pathwise hη hγ hε hK hR ℓ s hs i
    have hZ1 : Zw (fun _ => 1) ε ℓ T s = ε * ∑ j, ((s.1 j : ℕ) : ℝ) - ∑ j, cumLoss ℓ T j := by
      simp [Zw, Finset.sum_sub_distrib, Finset.mul_sum]
    have hZ2 : Zw (fun j => if j = i then 1 else 0) ε ℓ T s = ε * ((s.1 i : ℕ) : ℝ) - cumLoss ℓ T i := by
      simp [Zw]
    rw [hZ1, hZ2]
    by_cases hB : B ≤ ((s.2 : ℕ) : ℝ) - cumLoss ℓ T i
    · rw [if_pos hB]
      by_contra hcon
      push_neg at hcon
      have hn1 : ¬ c ≤ ε * ∑ j, ((s.1 j : ℕ) : ℝ) - ∑ j, cumLoss ℓ T j := by
        intro h; rw [if_pos h] at hcon; split_ifs at hcon <;> linarith
      have hn2 : ¬ c ≤ ε * ((s.1 i : ℕ) : ℝ) - cumLoss ℓ T i := by
        intro h; rw [if_pos h] at hcon; split_ifs at hcon <;> linarith
      push_neg at hn1 hn2
      have hg : 0 ≤ γ + η / 2 := by positivity
      have hBdef : B = log n / η + (γ + η / 2) * (∑ j, cumLoss ℓ T j + c) + T * ((1 + γ) * ε) + c := rfl
      have h3 : (γ + η / 2) * (ε * ∑ j, ((s.1 j : ℕ) : ℝ)) ≤
          (γ + η / 2) * (∑ j, cumLoss ℓ T j + c) := mul_le_mul_of_nonneg_left (by linarith) hg
      have e : (γ + η / 2) * ε * ∑ j, ((s.1 j : ℕ) : ℝ) = (γ + η / 2) * (ε * ∑ j, ((s.1 j : ℕ) : ℝ)) := by ring
      linarith
    · rw [if_neg hB]; positivity
  calc probGe M ℓ T (fun s => ((s.2 : ℕ) : ℝ) - cumLoss ℓ T i) B
      ≤ probGe M ℓ T (Zw (fun _ => 1) ε ℓ T) c +
          probGe M ℓ T (Zw (fun j => if j = i then 1 else 0) ε ℓ T) c := by
        unfold probGe
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun s _ => ?_
        by_cases hs : M.stateDist ℓ T s = 0
        · simp [hs]
        · rw [← mul_add]
          exact mul_le_mul_of_nonneg_left (hpt s hs) ENNReal.toReal_nonneg
    _ ≤ δ + δ := add_le_add h1 h2
    _ = 2 * δ := by ring


include hη hγ hε in
/-- The realized-loss counter has expectation equal to the cumulative expected loss (no saturation). -/
theorem expect_counter (hK : T * Mb γ ε ≤ K) (hR : T ≤ R) (ℓ : LossSeq n) :
    ∀ t, t ≤ T → expect (machine n η γ ε K R) ℓ t (fun s => ((s.2 : ℕ) : ℝ)) =
      ∑ u ∈ Finset.range t, (machine n η γ ε K R).expLoss ℓ u := by
  intro t
  induction t with
  | zero =>
    intro _
    unfold Pool.P0012.expect
    have := Pool.P0016.sum_pure_toReal (((fun _ => 0, 0)) : St n K R) (fun s => ((s.2 : ℕ) : ℝ))
    simp only [Finset.range_zero, Finset.sum_empty]
    have hs0 : (machine n η γ ε K R).stateDist ℓ 0 = PMF.pure ((fun _ => 0, 0) : St n K R) := rfl
    rw [hs0]
    convert this using 1
    simp
  | succ t ih =>
    intro ht
    rw [expect_succ, Finset.sum_range_succ, ← ih (by omega), Pool.P0012.expLoss_eq_expect,
      ← Pool.P0012.expect_add]
    unfold Pool.P0012.expect
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hs : (machine n η γ ε K R).stateDist ℓ t s = 0
    · simp [hs]
    congr 1
    obtain ⟨-, hr, -⟩ := inv_reach hη hγ hε hK hR ℓ t (by omega) s hs
    dsimp only
    rw [stepExp_machine]
    have hstep : ∀ a, ((((step η γ ε s a (ℓ t a)).2 : ℕ)) : ℝ) = ((s.2 : ℕ) : ℝ) + ((ℓ t a).toNat : ℝ) := by
      intro a
      have : (s.2 : ℕ) + (ℓ t a).toNat ≤ R := by
        have : (ℓ t a).toNat ≤ 1 := by cases ℓ t a <;> simp
        omega
      simp only [step, capAdd]
      rw [Nat.min_eq_left this]; push_cast; ring
    simp only [hstep, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_prob, one_mul]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [show (machine n η γ ε K R).act t s a = actPMF η ε s a from rfl, actPMF_toReal]

include hη hγ hε in
/-- **Expected regret** from the high-probability bound: `regret ≤ B + 2δT` for `0 < δ ≤ 1`. -/
theorem regret_le (hK : T * Mb γ ε ≤ K) (hR : T ≤ R) (ℓ : LossSeq n) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    regret (machine n η γ ε K R) ℓ T ≤
      log n / η + (γ + η / 2) * (∑ j, cumLoss ℓ T j + log (1 / δ) / (2 * γ)) +
        T * ((1 + γ) * ε) + log (1 / δ) / (2 * γ) + 2 * δ * T := by
  obtain ⟨i, hi⟩ := exists_bestLoss_eq ℓ T
  set B := log n / η + (γ + η / 2) * (∑ j, cumLoss ℓ T j + log (1 / δ) / (2 * γ)) +
        T * ((1 + γ) * ε) + log (1 / δ) / (2 * γ) with hBdef
  set M := machine n η γ ε K R
  have hp := regret_whp hη hγ hε hK hR ℓ i hδ
  have hE := expect_counter hη hγ hε hK hR ℓ T le_rfl
  have hLi : 0 ≤ cumLoss ℓ T i := cumLoss_nonneg ℓ T i
  have hc0 : 0 ≤ log (1 / δ) / (2 * γ) :=
    div_nonneg (log_nonneg (by rw [one_div]; exact one_le_inv_iff₀.2 ⟨hδ, hδ1⟩)) (by positivity)
  have hB0 : 0 ≤ B := by
    have h1 : 0 ≤ log n / η :=
      div_nonneg (log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne n))) hη.le
    have h2 : 0 ≤ ∑ j, cumLoss ℓ T j := Finset.sum_nonneg fun j _ => cumLoss_nonneg ℓ T j
    have h3 : 0 ≤ (γ + η / 2) * (∑ j, cumLoss ℓ T j + log (1 / δ) / (2 * γ)) := by positivity
    have h4 : 0 ≤ (T : ℝ) * ((1 + γ) * ε) := by positivity
    rw [hBdef]; linarith
  have hpt : ∀ s, M.stateDist ℓ T s ≠ 0 →
      ((s.2 : ℕ) : ℝ) - cumLoss ℓ T i ≤
        B + T * (if B ≤ ((s.2 : ℕ) : ℝ) - cumLoss ℓ T i then 1 else 0) := by
    intro s hs
    obtain ⟨-, hr, -⟩ := inv_reach hη hγ hε hK hR ℓ T le_rfl s hs
    have hrT : ((s.2 : ℕ) : ℝ) ≤ T := by exact_mod_cast hr
    split_ifs with h
    · linarith
    · push_neg at h; linarith
  have hmono := Pool.P0023.expect_mono_of_support M ℓ T hpt
  have hlhs : expect M ℓ T (fun s => ((s.2 : ℕ) : ℝ) - cumLoss ℓ T i) =
      ∑ u ∈ Finset.range T, M.expLoss ℓ u - cumLoss ℓ T i := by
    unfold Pool.P0012.expect
    simp only [mul_sub, Finset.sum_sub_distrib]
    have h1 := Pool.P0016.expect_const M ℓ T (cumLoss ℓ T i)
    unfold Pool.P0012.expect at h1 hE
    rw [hE, h1]
  have hrhs : expect M ℓ T (fun s => B + T * (if B ≤ ((s.2 : ℕ) : ℝ) - cumLoss ℓ T i then 1 else 0)) =
      B + T * probGe M ℓ T (fun s => ((s.2 : ℕ) : ℝ) - cumLoss ℓ T i) B := by
    rw [Pool.P0012.expect_add, Pool.P0016.expect_const]
    unfold Pool.P0012.expect probGe
    rw [Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun s _ => by ring
  rw [hlhs, hrhs] at hmono
  unfold regret
  rw [hi]
  have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have := mul_le_mul_of_nonneg_left hp hT0
  linarith

end Inv

/-! ### Memory and tuned parameters -/

lemma card_machine [NeZero n] (η γ ε : ℝ) (K R : ℕ) :
    Fintype.card (machine n η γ ε K R).State = (K + 1) ^ n * (R + 1) := by
  change Fintype.card (St n K R) = _
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]

theorem memBits_machine [NeZero n] (η γ ε : ℝ) (K R : ℕ) :
    (machine n η γ ε K R).memBits = n * Real.logb 2 (K + 1) + Real.logb 2 (R + 1) := by
  rw [Machine.memBits, card_machine]
  push_cast
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow]

lemma probGe_anti {n : ℕ} (M : Machine n) (ℓ : LossSeq n) (t : ℕ) (f : M.State → ℝ) {c c' : ℝ}
    (h : c ≤ c') : probGe M ℓ t f c' ≤ probGe M ℓ t f c := by
  unfold probGe
  refine Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  split_ifs with h1 h2
  · norm_num
  · exact absurd (h.trans h1) h2
  · norm_num
  · norm_num

/-- Tuned IX parameter `γ = √((1 + log n)/(4nT))`. -/
noncomputable def gamT (n T : ℕ) : ℝ := Real.sqrt ((1 + Real.log n) / (4 * n * T))

/-- The tuned machine: `η = 2γ`, `ε = 1/T`, counter caps `K = T·⌊1/(γε)⌋`, `R = T`. -/
noncomputable def tuned (n : ℕ) [NeZero n] (T : ℕ) : Machine n :=
  machine n (2 * gamT n T) (gamT n T) (1 / T) (T * Mb (gamT n T) (1 / T)) T

/-- **Tuned high-probability regret of EXP3-IX**: for `T ≥ 1`, `0 < δ`, every loss sequence and every arm `i`,
with probability at least `1 − 2δ`,
`realized loss − L_i(T) < 2√((1 + log n) n T) + 2 + log(1/δ)·(1 + √(nT/(1 + log n)))`. -/
theorem tuned_whp [NeZero n] (T : ℕ) (hT : 1 ≤ T) (ℓ : LossSeq n) (i : Fin n) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) :
    probGe (tuned n T) ℓ T (fun s => ((s.2 : ℕ) : ℝ) - cumLoss ℓ T i)
      (2 * Real.sqrt ((1 + Real.log n) * n * T) + 2 +
        Real.log (1 / δ) * (1 + Real.sqrt (n * T / (1 + Real.log n)))) ≤ 2 * δ := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne n)
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hlogn : 0 ≤ Real.log n := Real.log_nonneg hn1
  set A := 1 + Real.log n with hA
  have hA1 : 1 ≤ A := by linarith
  set γ := gamT n T with hγdef
  have hγ : 0 < γ := Real.sqrt_pos.2 (by positivity)
  have hγsq : γ ^ 2 = A / (4 * n * T) := Real.sq_sqrt (by positivity)
  have hε : (0 : ℝ) < 1 / T := by positivity
  have h := regret_whp (η := 2 * γ) (by positivity) hγ hε (T := T) le_rfl le_rfl ℓ i hδ
  refine le_trans (probGe_anti _ ℓ T _ ?_) h
  -- bound the threshold
  have hc0 : 0 ≤ Real.log (1 / δ) := log_nonneg (by rw [one_div]; exact one_le_inv_iff₀.2 ⟨hδ, hδ1⟩)
  have hsumL : ∑ j, cumLoss ℓ T j ≤ n * T := by
    calc ∑ j, cumLoss ℓ T j ≤ ∑ _j : Fin n, (T : ℝ) := Finset.sum_le_sum fun j _ => by
          unfold cumLoss
          calc ∑ t ∈ Finset.range T, ((ℓ t j).toNat : ℝ) ≤ ∑ _t ∈ Finset.range T, (1 : ℝ) :=
                Finset.sum_le_sum fun t _ => by cases ℓ t j <;> simp
            _ = T := by simp
      _ = n * T := by simp
  -- key identities
  have hS1 : A / (2 * γ) = Real.sqrt (A * n * T) := by
    rw [div_eq_iff (by positivity)]
    have hs : Real.sqrt (A * n * T) ^ 2 = A * n * T := Real.sq_sqrt (by positivity)
    have hpos : 0 < Real.sqrt (A * n * T) := Real.sqrt_pos.2 (by positivity)
    -- (√(A n T) · 2γ)² = A² and both positive
    have : (Real.sqrt (A * n * T) * (2 * γ)) ^ 2 = A ^ 2 := by
      rw [mul_pow, hs, mul_pow, hγsq]; field_simp; ring
    have h2 : 0 < Real.sqrt (A * n * T) * (2 * γ) := by positivity
    nlinarith [sq_nonneg (Real.sqrt (A * n * T) * (2 * γ) - A)]
  have hS2 : 2 * γ * (n * T) = Real.sqrt (A * n * T) := by
    have hs : Real.sqrt (A * n * T) ^ 2 = A * n * T := Real.sq_sqrt (by positivity)
    have : (2 * γ * (n * T)) ^ 2 = A * n * T := by
      rw [mul_pow, mul_pow, hγsq]; field_simp; ring
    have h1 : 0 ≤ 2 * γ * (n * T) := by positivity
    have h2 : 0 ≤ Real.sqrt (A * n * T) := Real.sqrt_nonneg _
    nlinarith [sq_nonneg (2 * γ * (n * T) - Real.sqrt (A * n * T)),
      sq_nonneg (2 * γ * (n * T) + Real.sqrt (A * n * T))]
  have hS3 : 1 / (2 * γ) = Real.sqrt (n * T / A) := by
    have hs : Real.sqrt (n * T / A) ^ 2 = n * T / A := Real.sq_sqrt (by positivity)
    have : (1 / (2 * γ)) ^ 2 = n * T / A := by
      rw [div_pow, mul_pow, hγsq]; field_simp; ring
    have h1 : 0 ≤ 1 / (2 * γ) := by positivity
    have h2 : 0 ≤ Real.sqrt (n * T / A) := Real.sqrt_nonneg _
    nlinarith [sq_nonneg (1 / (2 * γ) - Real.sqrt (n * T / A)),
      sq_nonneg (1 / (2 * γ) + Real.sqrt (n * T / A))]
  have hγ1 : γ ≤ 1 := by
    have : γ ^ 2 ≤ 1 := by
      rw [hγsq, div_le_one (by positivity)]
      have : Real.log n ≤ n - 1 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < n by linarith); linarith
      nlinarith
    nlinarith
  have e1 : Real.log n / (2 * γ) ≤ Real.sqrt (A * n * T) := by
    rw [← hS1]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have e2 : (γ + 2 * γ / 2) * (∑ j, cumLoss ℓ T j) ≤ Real.sqrt (A * n * T) := by
    rw [← hS2]
    have : γ + 2 * γ / 2 = 2 * γ := by ring
    rw [this]; exact mul_le_mul_of_nonneg_left hsumL (by positivity)
  have e3 : (γ + 2 * γ / 2) * (Real.log (1 / δ) / (2 * γ)) = Real.log (1 / δ) := by
    field_simp; ring
  have e4 : (T : ℝ) * ((1 + γ) * (1 / T)) ≤ 2 := by
    rw [show (T : ℝ) * ((1 + γ) * (1 / T)) = 1 + γ by field_simp]; linarith
  have e5 : Real.log (1 / δ) / (2 * γ) = Real.log (1 / δ) * Real.sqrt (n * T / A) := by
    rw [← hS3]; ring
  rw [mul_add (γ + 2 * γ / 2), e3, e5]
  have hAnT : Real.sqrt (A * n * T) = Real.sqrt ((1 + Real.log n) * n * T) := by rw [hA]
  have hnTA : Real.sqrt (n * T / A) = Real.sqrt (n * T / (1 + Real.log n)) := by rw [hA]
  rw [← hAnT, ← hnTA]
  nlinarith [e1, e2, e4]
