import Pool.Prelude

/-!
# Kullback–Leibler divergence of finite vectors, and Pinsker's inequality

Elementary information-theory tools on a finite type, stated for real vectors (no measure theory),
so that they apply directly to the real-valued state laws of P0001 machines.

* `klv p q = ∑ a, p a * log (p a / q a)`: the Kullback–Leibler divergence of two nonnegative
  vectors. With the conventions of `Real.log` (`log 0 = 0`), it is the usual divergence whenever
  `q a = 0 → p a = 0` (absolute continuity), which every statement below assumes where needed.
* `log_sum_le`: the log-sum inequality on a finset.
* `push μ K y = ∑ x, μ x * K x y` and `klv_push_le`: one step of a chain,
  `KL(μK ‖ μ'K') ≤ KL(μ ‖ μ') + ∑ₓ μ x · KL(K x ‖ K' x)` (chain rule followed by data processing).
  Special cases: data processing (`K = K'`) and convexity of mixtures (`μ = μ'`).
* `klv_nonneg` (Gibbs), `klv_self`.
* `bin_pinsker`, `pinsker`: Pinsker's inequality `(∑ |p - q|)² ≤ 2 KL(p ‖ q)` for probability
  vectors with `q a = 0 → p a = 0`.
* `bern`, `klv_bern_half_le`: Bernoulli vectors and `KL(Ber(1/2) ‖ Ber(1/2 - ε)) ≤ 4 ε²` when
  `4 ε² ≤ 1/2`.
-/

open Real Finset

namespace Pool.P0035

variable {α : Type*} [Fintype α]

/-- KL divergence of two nonnegative vectors on a finite type (no normalisation assumed). -/
noncomputable def klv (p q : α → ℝ) : ℝ := ∑ a, p a * Real.log (p a / q a)

/-- Log-sum inequality on a finset, with `b i = 0 → a i = 0`. -/
lemma log_sum_le {ι : Type*} (s : Finset ι) (a b : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i)
    (hb : ∀ i ∈ s, 0 ≤ b i) (hab : ∀ i ∈ s, b i = 0 → a i = 0) :
    (∑ i ∈ s, a i) * Real.log ((∑ i ∈ s, a i) / ∑ i ∈ s, b i) ≤
      ∑ i ∈ s, a i * Real.log (a i / b i) := by
  classical
  -- restrict to the support of `b`
  set s' := s.filter (fun i => b i ≠ 0) with hs'
  have hA : ∑ i ∈ s, a i = ∑ i ∈ s', a i := by
    rw [hs', Finset.sum_filter]
    refine Finset.sum_congr rfl fun i hi => ?_
    by_cases h : b i = 0
    · simp [h, hab i hi h]
    · simp [h]
  have hB : ∑ i ∈ s, b i = ∑ i ∈ s', b i := by
    rw [hs', Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : b i = 0 <;> simp [h]
  have hR : ∑ i ∈ s, a i * Real.log (a i / b i) = ∑ i ∈ s', a i * Real.log (a i / b i) := by
    rw [hs', Finset.sum_filter]
    refine Finset.sum_congr rfl fun i hi => ?_
    by_cases h : b i = 0
    · simp [h, hab i hi h]
    · simp [h]
  rw [hA, hB, hR]
  have hbpos : ∀ i ∈ s', 0 < b i := by
    intro i hi
    rw [hs', Finset.mem_filter] at hi
    exact lt_of_le_of_ne (hb i hi.1) (Ne.symm hi.2)
  have ha' : ∀ i ∈ s', 0 ≤ a i := fun i hi => ha i (Finset.mem_filter.1 hi).1
  rcases (Finset.sum_nonneg fun i hi => (hbpos i hi).le : 0 ≤ ∑ i ∈ s', b i).lt_or_eq with
    hBpos | hB0
  · set B := ∑ i ∈ s', b i
    -- Jensen for x log x with weights b i / B at points a i / b i
    have hw0 : ∀ i ∈ s', 0 ≤ b i / B := fun i hi => div_nonneg (hbpos i hi).le hBpos.le
    have hw1 : ∑ i ∈ s', b i / B = 1 := by
      rw [← Finset.sum_div]; exact div_self hBpos.ne'
    have hmem : ∀ i ∈ s', a i / b i ∈ Set.Ici (0 : ℝ) := fun i hi =>
      Set.mem_Ici.2 (div_nonneg (ha' i hi) (hbpos i hi).le)
    have hJ := Real.convexOn_mul_log.map_sum_le hw0 hw1 hmem
    simp only [smul_eq_mul] at hJ
    have hpt : ∑ i ∈ s', b i / B * (a i / b i) = (∑ i ∈ s', a i) / B := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i hi => ?_
      field_simp [(hbpos i hi).ne']
    rw [hpt] at hJ
    have hrhs : ∑ i ∈ s', b i / B * (a i / b i * Real.log (a i / b i)) =
        (∑ i ∈ s', a i * Real.log (a i / b i)) / B := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i hi => ?_
      field_simp [(hbpos i hi).ne']
    rw [hrhs] at hJ
    have := mul_le_mul_of_nonneg_right hJ hBpos.le
    rw [div_mul_cancel₀ _ hBpos.ne'] at this
    calc (∑ i ∈ s', a i) * Real.log ((∑ i ∈ s', a i) / B)
        = (∑ i ∈ s', a i) / B * Real.log ((∑ i ∈ s', a i) / B) * B := by
          field_simp
      _ ≤ _ := this
  · -- empty support: everything is zero
    have hempty : ∀ i ∈ s', b i = 0 := by
      intro i hi
      have := (Finset.sum_eq_zero_iff_of_nonneg fun j hj => (hbpos j hj).le).1 hB0.symm i hi
      exact this
    have hs'e : s' = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro i hi
      exact (hbpos i hi).ne' (hempty i hi)
    simp [hs'e]

/-- Push-forward of a vector through a (row) kernel. -/
noncomputable def push {X Y : Type*} [Fintype X] (μ : X → ℝ) (K : X → Y → ℝ) (y : Y) : ℝ :=
  ∑ x, μ x * K x y

/-- One step of a chain: the divergence after the step is at most the divergence before plus the
average divergence of the kernels (chain rule followed by data processing). -/
lemma klv_push_le {X Y : Type*} [Fintype X] [Fintype Y] (μ μ' : X → ℝ) (K K' : X → Y → ℝ)
    (hμ0 : ∀ x, 0 ≤ μ x) (hμ'0 : ∀ x, 0 ≤ μ' x) (hK0 : ∀ x y, 0 ≤ K x y)
    (hK'0 : ∀ x y, 0 ≤ K' x y) (hK1 : ∀ x, μ x ≠ 0 → ∑ y, K x y = 1)
    (hμac : ∀ x, μ' x = 0 → μ x = 0) (hKac : ∀ x y, μ x ≠ 0 → K' x y = 0 → K x y = 0) :
    klv (push μ K) (push μ' K') ≤ klv μ μ' + ∑ x, μ x * klv (K x) (K' x) := by
  -- termwise identity for the joint vector
  have hterm : ∀ x y, μ x * K x y * Real.log (μ x * K x y / (μ' x * K' x y)) =
      μ x * K x y * Real.log (μ x / μ' x) + μ x * (K x y * Real.log (K x y / K' x y)) := by
    intro x y
    by_cases hμx : μ x = 0
    · simp [hμx]
    by_cases hKxy : K x y = 0
    · simp [hKxy]
    have hμ'x : μ' x ≠ 0 := fun h => hμx (hμac x h)
    have hK'xy : K' x y ≠ 0 := fun h => hKxy (hKac x y hμx h)
    have h1 : 0 < μ x := lt_of_le_of_ne (hμ0 x) (Ne.symm hμx)
    have h2 : 0 < K x y := lt_of_le_of_ne (hK0 x y) (Ne.symm hKxy)
    have h3 : 0 < μ' x := lt_of_le_of_ne (hμ'0 x) (Ne.symm hμ'x)
    have h4 : 0 < K' x y := lt_of_le_of_ne (hK'0 x y) (Ne.symm hK'xy)
    rw [show μ x * K x y / (μ' x * K' x y) = (μ x / μ' x) * (K x y / K' x y) by
      field_simp]
    rw [Real.log_mul (div_pos h1 h3).ne' (div_pos h2 h4).ne']
    ring
  have hfiber : ∀ y, push μ K y * Real.log (push μ K y / push μ' K' y) ≤
      ∑ x, μ x * K x y * Real.log (μ x * K x y / (μ' x * K' x y)) := by
    intro y
    have := log_sum_le Finset.univ (fun x => μ x * K x y) (fun x => μ' x * K' x y)
      (fun x _ => mul_nonneg (hμ0 x) (hK0 x y)) (fun x _ => mul_nonneg (hμ'0 x) (hK'0 x y))
      (by
        intro x _ h
        rcases mul_eq_zero.1 h with h' | h'
        · simp [hμac x h']
        · by_cases hμx : μ x = 0
          · simp [hμx]
          · simp [hKac x y hμx h'])
    simpa [push] using this
  calc klv (push μ K) (push μ' K') = ∑ y, push μ K y * Real.log (push μ K y / push μ' K' y) := rfl
    _ ≤ ∑ y, ∑ x, μ x * K x y * Real.log (μ x * K x y / (μ' x * K' x y)) :=
        Finset.sum_le_sum fun y _ => hfiber y
    _ = ∑ x, ∑ y, (μ x * K x y * Real.log (μ x / μ' x) +
          μ x * (K x y * Real.log (K x y / K' x y))) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => hterm x y
    _ = ∑ x, (μ x * Real.log (μ x / μ' x) + μ x * klv (K x) (K' x)) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        by_cases hμx : μ x = 0
        · simp [hμx]
        · have : ∑ y, μ x * K x y * Real.log (μ x / μ' x) = μ x * Real.log (μ x / μ' x) := by
            rw [← Finset.sum_mul, ← Finset.mul_sum, hK1 x hμx, mul_one]
          rw [this]; rfl
    _ = klv μ μ' + ∑ x, μ x * klv (K x) (K' x) := by
        rw [Finset.sum_add_distrib]; rfl

/-! ### Pinsker's inequality -/

/-- Binary Pinsker, the case `P ≤ Q < 1`. -/
lemma bin_pinsker_aux (P Q : ℝ) (hP0 : 0 ≤ P) (hPQ : P ≤ Q) (hQ1 : Q < 1) (hQ0 : 0 < Q) :
    2 * (P - Q) ^ 2 ≤ P * Real.log (P / Q) + (1 - P) * Real.log ((1 - P) / (1 - Q)) := by
  set g : ℝ → ℝ := fun x => P * Real.log P - P * Real.log x + (1 - P) * Real.log (1 - P) -
    (1 - P) * Real.log (1 - x) - 2 * (P - x) ^ 2 with hg
  have hcont : ContinuousOn g (Set.Icc P Q) := by
    have h1 : ContinuousOn (fun x => P * Real.log x) (Set.Icc P Q) := by
      rcases hP0.lt_or_eq with hP | hP
      · exact continuousOn_const.mul (Real.continuousOn_log.mono fun x hx =>
          (lt_of_lt_of_le hP hx.1).ne')
      · rw [← hP]; simp only [zero_mul]; exact continuousOn_const
    have h2 : ContinuousOn (fun x => (1 - P) * Real.log (1 - x)) (Set.Icc P Q) :=
      continuousOn_const.mul ((Real.continuousOn_log.comp (continuousOn_const.sub continuousOn_id))
        fun x hx => by
          simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
          intro h
          have h' : (1 : ℝ) - x = 0 := h
          linarith [hx.2])
    exact ((((continuousOn_const.sub h1).add continuousOn_const).sub h2).sub
      ((continuousOn_const.sub continuousOn_id).pow 2 |>.const_smul (2 : ℝ)))
  have hderiv : ∀ x ∈ Set.Ioo P Q, HasDerivAt g
      (-(P / x) + (1 - P) / (1 - x) + 4 * (P - x)) x := by
    intro x hx
    have hx0 : 0 < x := lt_of_le_of_lt hP0 hx.1
    have hx1 : 0 < 1 - x := by linarith [hx.2]
    have d1 : HasDerivAt (fun x => P * Real.log x) (P * x⁻¹) x :=
      (Real.hasDerivAt_log hx0.ne').const_mul P
    have d2 : HasDerivAt (fun x => (1 - P) * Real.log (1 - x)) ((1 - P) * ((1 - x)⁻¹ * (-1))) x := by
      have := ((hasDerivAt_id x).const_sub 1).log hx1.ne'
      simpa [div_eq_mul_inv, mul_comm] using this.const_mul (1 - P)
    have d3 : HasDerivAt (fun x => 2 * (P - x) ^ 2) (2 * (2 * (P - x) * (-1))) x := by
      have := (((hasDerivAt_id x).const_sub P).pow 2).const_mul 2
      simpa using this
    have := (((hasDerivAt_const x (P * Real.log P)).sub d1).add
      (hasDerivAt_const x ((1 - P) * Real.log (1 - P)))).sub d2 |>.sub d3
    convert this using 1
    field_simp
    ring
  have hmono : MonotoneOn g (Set.Icc P Q) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc P Q) hcont
    · intro x hx
      rw [interior_Icc] at hx
      exact (hderiv x hx).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hderiv x hx).deriv]
      have hx0 : 0 < x := lt_of_le_of_lt hP0 hx.1
      have hx1 : 0 < 1 - x := by linarith [hx.2]
      have key : -(P / x) + (1 - P) / (1 - x) + 4 * (P - x) =
          (x - P) * ((1 - 4 * x * (1 - x)) / (x * (1 - x))) := by
        field_simp
        ring
      rw [key]
      apply mul_nonneg (by linarith [hx.1])
      apply div_nonneg _ (mul_pos hx0 hx1).le
      nlinarith [sq_nonneg (2 * x - 1)]
  have hgP : g P = 0 := by simp [hg]
  have hle := hmono ⟨le_refl P, hPQ⟩ ⟨hPQ, le_refl Q⟩ hPQ
  rw [hgP] at hle
  have hQ1' : 0 < 1 - Q := by linarith
  have e1 : P * Real.log (P / Q) = P * Real.log P - P * Real.log Q := by
    rcases hP0.lt_or_eq with hP | hP
    · rw [Real.log_div hP.ne' hQ0.ne']; ring
    · rw [← hP]; simp
  have e2 : (1 - P) * Real.log ((1 - P) / (1 - Q)) =
      (1 - P) * Real.log (1 - P) - (1 - P) * Real.log (1 - Q) := by
    rcases (show (0:ℝ) ≤ 1 - P by linarith).lt_or_eq with hP | hP
    · rw [Real.log_div hP.ne' hQ1'.ne']; ring
    · rw [← hP]; simp
  rw [e1, e2]
  simp only [hg] at hle
  linarith

/-- Binary Pinsker inequality: `2 (P - Q)² ≤ kl(P ‖ Q)` for `P ∈ [0,1]`, `Q ∈ (0,1)`. -/
lemma bin_pinsker (P Q : ℝ) (hP0 : 0 ≤ P) (hP1 : P ≤ 1) (hQ0 : 0 < Q) (hQ1 : Q < 1) :
    2 * (P - Q) ^ 2 ≤ P * Real.log (P / Q) + (1 - P) * Real.log ((1 - P) / (1 - Q)) := by
  rcases le_total P Q with h | h
  · exact bin_pinsker_aux P Q hP0 h hQ1 hQ0
  · have := bin_pinsker_aux (1 - P) (1 - Q) (by linarith) (by linarith) (by linarith) (by linarith)
    simp only [sub_sub_cancel] at this
    nlinarith [this]

/-- Gibbs' inequality. -/
lemma klv_nonneg (p q : α → ℝ) (hp : ∀ a, 0 ≤ p a) (hq : ∀ a, 0 ≤ q a)
    (hac : ∀ a, q a = 0 → p a = 0) (hp1 : ∑ a, p a = 1) (hq1 : ∑ a, q a = 1) :
    0 ≤ klv p q := by
  have := log_sum_le Finset.univ p q (fun a _ => hp a) (fun a _ => hq a) (fun a _ => hac a)
  rw [hp1, hq1] at this
  simpa [klv] using this

/-- Pinsker's inequality for probability vectors on a finite type. -/
lemma pinsker (p q : α → ℝ) (hp : ∀ a, 0 ≤ p a) (hq : ∀ a, 0 ≤ q a)
    (hac : ∀ a, q a = 0 → p a = 0) (hp1 : ∑ a, p a = 1) (hq1 : ∑ a, q a = 1) :
    (∑ a, |p a - q a|) ^ 2 ≤ 2 * klv p q := by
  classical
  set A := Finset.univ.filter (fun a => q a ≤ p a) with hA
  set P := ∑ a ∈ A, p a
  set Q := ∑ a ∈ A, q a
  have hPc : ∑ a ∈ Aᶜ, p a = 1 - P := by
    rw [← hp1, ← Finset.sum_add_sum_compl A p]; ring
  have hQc : ∑ a ∈ Aᶜ, q a = 1 - Q := by
    rw [← hq1, ← Finset.sum_add_sum_compl A q]; ring
  have habs : ∑ a, |p a - q a| = 2 * (P - Q) := by
    rw [← Finset.sum_add_sum_compl A]
    have h1 : ∑ a ∈ A, |p a - q a| = P - Q := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [hA, Finset.mem_filter] at ha
      exact abs_of_nonneg (by linarith [ha.2])
    have h2 : ∑ a ∈ Aᶜ, |p a - q a| = (1 - Q) - (1 - P) := by
      rw [← hPc, ← hQc, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [hA, Finset.mem_compl, Finset.mem_filter] at ha
      push Not at ha
      rw [abs_of_neg (by linarith [ha (Finset.mem_univ a)])]
      ring
    rw [h1, h2]; ring
  have hsplit : klv p q = ∑ a ∈ A, p a * Real.log (p a / q a) +
      ∑ a ∈ Aᶜ, p a * Real.log (p a / q a) := by
    rw [klv, ← Finset.sum_add_sum_compl A]
  have hA_ls := log_sum_le A p q (fun a _ => hp a) (fun a _ => hq a) (fun a _ => hac a)
  have hAc_ls := log_sum_le Aᶜ p q (fun a _ => hp a) (fun a _ => hq a) (fun a _ => hac a)
  rw [hPc, hQc] at hAc_ls
  have hP0 : 0 ≤ P := Finset.sum_nonneg fun a _ => hp a
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun a _ => hq a
  have hP1 : P ≤ 1 := by linarith [Finset.sum_nonneg fun a (_ : a ∈ Aᶜ) => hp a]
  have hQ1 : Q ≤ 1 := by linarith [Finset.sum_nonneg fun a (_ : a ∈ Aᶜ) => hq a]
  have hkl0 := klv_nonneg p q hp hq hac hp1 hq1
  rw [habs]
  rcases hQ0.lt_or_eq with hQpos | hQz
  · rcases hQ1.lt_or_eq with hQlt | hQe
    · have := bin_pinsker P Q hP0 hP1 hQpos hQlt
      nlinarith [hA_ls, hAc_ls, hsplit]
    · -- `Q = 1`: then `p = 0` off `A`, so `P = 1`
      have hzero : ∀ a ∈ Aᶜ, q a = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun a _ => hq a).1 (by rw [hQc, hQe]; ring)
      have hPe : 1 - P = 0 := by
        rw [← hPc]; exact Finset.sum_eq_zero fun a ha => hac a (hzero a ha)
      have : P - Q = 0 := by linarith
      rw [this]; nlinarith
  · -- `Q = 0`: then `p = 0` on `A`, so `P = 0`
    have hzero : ∀ a ∈ A, q a = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun a _ => hq a).1 hQz.symm
    have hPe : P = 0 := Finset.sum_eq_zero fun a ha => hac a (hzero a ha)
    rw [hPe, ← hQz]; nlinarith

lemma klv_self (p : α → ℝ) (hp : ∀ a, 0 ≤ p a) : klv p p = 0 := by
  unfold klv
  refine Finset.sum_eq_zero fun a _ => ?_
  rcases (hp a).lt_or_eq with h | h
  · rw [div_self h.ne', Real.log_one, mul_zero]
  · rw [← h]; simp

/-! ### Bernoulli vectors -/

/-- The Bernoulli vector on `Bool` with `bern p true = p`. -/
def bern (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

lemma sum_bern (p : ℝ) : ∑ b, bern p b = 1 := by simp [bern]

lemma bern_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (b : Bool) : 0 ≤ bern p b := by
  cases b <;> simp [bern] <;> linarith

lemma bern_pos {p : ℝ} (h0 : 0 < p) (h1 : p < 1) (b : Bool) : 0 < bern p b := by
  cases b <;> simp [bern] <;> linarith

/-- `kl(1/2 ‖ 1/2 - ε) ≤ 4 ε²` for `0 ≤ ε` and `4 ε² ≤ 1/2`. -/
lemma klv_bern_half_le (ε : ℝ) (hε : 0 ≤ ε) (hε2 : 4 * ε ^ 2 ≤ 1 / 2) :
    klv (bern (1 / 2)) (bern (1 / 2 - ε)) ≤ 4 * ε ^ 2 := by
  have hε1 : ε < 1 / 2 := by nlinarith
  have hpos1 : 0 < 1 - 2 * ε := by linarith
  have hpos2 : 0 < 1 + 2 * ε := by linarith
  have hprod : 0 < 1 - 4 * ε ^ 2 := by linarith
  have e : klv (bern (1 / 2)) (bern (1 / 2 - ε)) = -(1 / 2) * Real.log (1 - 4 * ε ^ 2) := by
    simp only [klv, Fintype.univ_bool, Finset.mem_singleton, Bool.true_eq_false,
      not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, bern, if_true]
    simp only [Bool.false_eq_true, if_false]
    have h1 : (1 : ℝ) / 2 / (1 / 2 - ε) = (1 - 2 * ε)⁻¹ := by field_simp
    have h2 : (1 - 1 / 2 : ℝ) / (1 - (1 / 2 - ε)) = (1 + 2 * ε)⁻¹ := by
      rw [show (1 - (1 / 2 - ε) : ℝ) = (1 + 2 * ε) / 2 by ring]
      field_simp
      ring
    rw [h1, h2, Real.log_inv, Real.log_inv]
    have : (1 - 4 * ε ^ 2) = (1 - 2 * ε) * (1 + 2 * ε) := by ring
    rw [this, Real.log_mul hpos1.ne' hpos2.ne']
    ring
  rw [e]
  have hlog : Real.log (1 - 4 * ε ^ 2)⁻¹ ≤ (1 - 4 * ε ^ 2)⁻¹ - 1 :=
    Real.log_le_sub_one_of_pos (inv_pos.2 hprod)
  rw [Real.log_inv] at hlog
  have hinv : (1 - 4 * ε ^ 2)⁻¹ - 1 ≤ 8 * ε ^ 2 := by
    rw [inv_eq_one_div, div_sub_one hprod.ne', div_le_iff₀ hprod]
    nlinarith
  linarith

end Pool.P0035
