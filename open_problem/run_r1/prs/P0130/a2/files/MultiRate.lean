import Pool.P0054.Dyadic

/-!
# Sleeping experts with one learning rate per specialist (Prod-type), and length-adaptive interval regret

Specialists `i` with priors `q i > 0`, awake sets `aw t i`, losses `c t i ∈ [0, M]` and their OWN
learning rates `η i ∈ (0, 1/(2M)]`. The learner (`mrAlg`) averages the awake specialists' losses with
weights `η_i w_t(i)`. An awake specialist's weight is multiplied by `1 + η_i (alg_t − c_t(i))` (Prod
update, Cesa-Bianchi–Mansour–Stoltz 2007; per-expert rates as in Gaillard–Stoltz–van Erven 2014's
ML-Prod with fixed rates). Asleep weights are frozen.

* `sum_mrW`: the total weight is conserved, because the weighting `η_i w_t(i)` makes the update's
  first-order term vanish.
* `mr_regret`: for every specialist `i`, pathwise,
  `Σ_{t<T, i awake} (alg_t − c_t(i)) ≤ log(Q/q_i)/η_i + 2 η_i Σ_{t<T, i awake} (alg_t − c_t(i))²`,
  via `log_one_add_ge` (`log(1+x) ≥ x − 2x²` for `x ≥ −1/2`).
* `mr_interval_le`: with P0054's dyadic specialists, the regret on `[u, v)` against a comparator is at most
  the sum over the dyadic pieces of `Λ/η_p + 2 η_p Σ_{piece} (alg − g)²`, each piece with its own rate.
* `mr_interval_sqrt`: with the level rate `lvRate M Λ k = min (1/(2M)) (√Λ/(2M√(2^k)))` on level-`k`
  pieces, the regret on `[u, v)` is `≤ (2L+1)·3M(√(Λ(v−u)) + Λ)`: length-adaptive, `Õ(M√|I|)` for every
  interval simultaneously, with no horizon-tuned rate.
-/

open Finset Real

namespace Pool.P0130

variable {ι : Type*} [Fintype ι] (q : ι → ℝ) (η : ι → ℝ) (aw : ℕ → ι → Bool) (c : ℕ → ι → ℝ)

/-- `Σ_{awake j} η_j w_j`. -/
noncomputable def den (w : ι → ℝ) (t : ℕ) : ℝ := ∑ j, if aw t j = true then η j * w j else 0

/-- `Σ_{awake j} η_j w_j c_t(j)`. -/
noncomputable def num (w : ι → ℝ) (t : ℕ) : ℝ := ∑ j, if aw t j = true then η j * w j * c t j else 0

/-- The weights: `w_0 = q`; an awake specialist is multiplied by `1 + η_i (alg_t − c_t(i))`. -/
noncomputable def mrW : ℕ → ι → ℝ
  | 0 => q
  | t + 1 => fun i =>
      if aw t i = true then
        mrW t i * (1 + η i * (num η aw c (mrW t) t / den η aw (mrW t) t - c t i))
      else mrW t i

/-- The learner's loss at round `t`: the average of the awake specialists' losses with weights
`η_j w_j` (the learner draws an awake specialist with probability `η_j w_j / Σ η w`). -/
noncomputable def mrAlg (t : ℕ) : ℝ := num η aw c (mrW q η aw c t) t / den η aw (mrW q η aw c t) t

/-- The play probability of specialist `i` at round `t` (`mrProb_nonneg`, `sum_mrProb`, `mrAlg_eq_sum`). -/
noncomputable def mrProb (t : ℕ) (i : ι) : ℝ :=
  if aw t i = true then η i * mrW q η aw c t i / den η aw (mrW q η aw c t) t else 0

variable {q η aw c}

/-- `log (1 + x) ≥ x − 2x²` for `x ≥ −1/2`. -/
lemma log_one_add_ge {x : ℝ} (hx : -(1 / 2) ≤ x) : x - 2 * x ^ 2 ≤ Real.log (1 + x) := by
  rcases le_or_gt x (1 / 2) with h | h
  · -- series bound with n = 1 at `-x`
    have habs : |-x| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith
    have hlt : |-x| < 1 := by linarith
    have := Real.abs_log_sub_add_sum_range_le hlt 1
    simp only [Finset.sum_range_one, pow_one, Nat.cast_zero, zero_add, div_one, sub_neg_eq_add] at this
    have hden : |-x| ^ (1 + 1) / (1 - |-x|) ≤ 2 * x ^ 2 := by
      rw [div_le_iff₀ (by linarith)]
      have : |-x| ^ (1 + 1) = x ^ 2 := by rw [abs_neg, pow_two, pow_two, ← abs_mul, abs_mul_self]
      rw [this]; nlinarith [sq_nonneg x]
    have h2 := (abs_le.1 (this.trans hden)).1
    linarith
  · have hpos : 0 < 1 + x := by linarith
    have h1 : x / (1 + x) ≤ Real.log (1 + x) := by
      have := Real.log_le_sub_one_of_pos (inv_pos.2 hpos)
      rw [Real.log_inv] at this
      have e : (1 + x)⁻¹ - 1 = -(x / (1 + x)) := by field_simp; ring
      linarith
    have h2 : x - 2 * x ^ 2 ≤ x / (1 + x) := by
      rw [le_div_iff₀ hpos]; nlinarith
    linarith

section Basic

variable {M : ℝ} (hM : 0 ≤ M) (hq : ∀ i, 0 < q i) (hη : ∀ i, 0 < η i) (hc : ∀ t i, 0 ≤ c t i ∧ c t i ≤ M)
  (hηM : ∀ i, η i * M ≤ 1 / 2)

include hM hη hc in
lemma alg_mem_aux {w : ι → ℝ} (hw : ∀ i, 0 < w i) (t : ℕ) :
    0 ≤ num η aw c w t / den η aw w t ∧ num η aw c w t / den η aw w t ≤ M := by
  have hd0 : 0 ≤ den η aw w t := Finset.sum_nonneg fun j _ => by
    split_ifs
    · exact (mul_pos (hη j) (hw j)).le
    · exact le_rfl
  have hn0 : 0 ≤ num η aw c w t := Finset.sum_nonneg fun j _ => by
    split_ifs
    · exact mul_nonneg (mul_pos (hη j) (hw j)).le (hc t j).1
    · exact le_rfl
  have hnM : num η aw c w t ≤ M * den η aw w t := by
    unfold num den
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    split_ifs
    · have := mul_le_mul_of_nonneg_left (hc t j).2 (mul_pos (hη j) (hw j)).le
      linarith
    · simp
  refine ⟨div_nonneg hn0 hd0, ?_⟩
  rcases hd0.eq_or_lt with h | h
  · rw [← h, div_zero]; exact hM
  · rw [div_le_iff₀ h]; linarith

include hM hq hη hc hηM in
/-- The weights stay positive. -/
theorem mrW_pos : ∀ t i, 0 < mrW q η aw c t i
  | 0, i => hq i
  | t + 1, i => by
    have ih := mrW_pos t
    obtain ⟨h0, hMa⟩ := alg_mem_aux (aw := aw) hM hη hc ih t
    simp only [mrW]
    split_ifs
    · apply mul_pos (ih i)
      have : η i * (num η aw c (mrW q η aw c t) t / den η aw (mrW q η aw c t) t - c t i) ≥ -(1 / 2) := by
        have h1 := (hc t i).2
        have := hηM i
        have hη0 := (hη i).le
        nlinarith
      linarith
    · exact ih i

include hM hq hη hc hηM in
lemma mrAlg_mem (t : ℕ) : 0 ≤ mrAlg q η aw c t ∧ mrAlg q η aw c t ≤ M :=
  alg_mem_aux (aw := aw) hM hη hc (mrW_pos (aw := aw) hM hq hη hc hηM t) t

include hM hq hη hc hηM in
/-- The play law is nonnegative. -/
theorem mrProb_nonneg (t : ℕ) (i : ι) : 0 ≤ mrProb q η aw c t i := by
  have hw := mrW_pos (aw := aw) hM hq hη hc hηM t
  have hd0 : 0 ≤ den η aw (mrW q η aw c t) t := Finset.sum_nonneg fun j _ => by
    split_ifs
    · exact (mul_pos (hη j) (hw j)).le
    · exact le_rfl
  unfold mrProb
  split_ifs
  · exact div_nonneg (mul_pos (hη i) (hw i)).le hd0
  · exact le_rfl

include hM hq hη hc hηM in
/-- The play law sums to `1` on every round where some specialist is awake. -/
theorem sum_mrProb (t : ℕ) (h : ∃ i, aw t i = true) : ∑ i, mrProb q η aw c t i = 1 := by
  have hw := mrW_pos (aw := aw) hM hq hη hc hηM t
  obtain ⟨i0, hi0⟩ := h
  have hpos : 0 < den η aw (mrW q η aw c t) t := by
    unfold den
    apply lt_of_lt_of_le _ (Finset.single_le_sum
      (f := fun j => if aw t j = true then η j * mrW q η aw c t j else 0)
      (fun k _ => by
        split_ifs
        · exact (mul_pos (hη k) (hw k)).le
        · exact le_rfl) (Finset.mem_univ i0))
    simp only [hi0, ite_true]
    exact mul_pos (hη i0) (hw i0)
  have : ∑ i, mrProb q η aw c t i = den η aw (mrW q η aw c t) t / den η aw (mrW q η aw c t) t := by
    unfold mrProb den
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl; intro j _; split_ifs <;> simp
  rw [this, div_self hpos.ne']

/-- The learner's loss is the expected loss of playing a specialist drawn from `mrProb`. -/
theorem mrAlg_eq_sum (t : ℕ) : mrAlg q η aw c t = ∑ i, mrProb q η aw c t i * c t i := by
  unfold mrAlg mrProb num
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl; intro j _; split_ifs <;> ring

include hM hq hη hc hηM in
/-- **Conservation of the total weight.** -/
theorem sum_mrW (t : ℕ) : ∑ i, mrW q η aw c t i = ∑ i, q i := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [← ih]
    set w := mrW q η aw c t
    have hw := mrW_pos (aw := aw) hM hq hη hc hηM t
    set a := num η aw c w t / den η aw w t
    have hdiff : ∑ i, mrW q η aw c (t + 1) i - ∑ i, w i =
        a * den η aw w t - num η aw c w t := by
      rw [← Finset.sum_sub_distrib]
      unfold den num
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp only [mrW]
      split_ifs <;> ring
    have hz : a * den η aw w t - num η aw c w t = 0 := by
      have hd0 : 0 ≤ den η aw w t := Finset.sum_nonneg fun j _ => by
        split_ifs
        · exact (mul_pos (hη j) (hw j)).le
        · exact le_rfl
      rcases hd0.eq_or_lt with h | h
      · -- no awake specialist: the numerator vanishes too
        have hall : ∀ j, aw t j = false := by
          intro j
          by_contra hj
          have hj' : aw t j = true := by simpa using hj
          have hpos : 0 < den η aw w t := by
            unfold den
            apply lt_of_lt_of_le _ (Finset.single_le_sum (f := fun j => if aw t j = true then η j * w j else 0)
              (fun k _ => by
                split_ifs
                · exact (mul_pos (hη k) (hw k)).le
                · exact le_rfl) (Finset.mem_univ j))
            simp only [hj', ite_true]
            exact mul_pos (hη j) (hw j)
          linarith
        have hn : num η aw c w t = 0 := by
          unfold num; apply Finset.sum_eq_zero; intro j _; simp [hall j]
        rw [hn, ← h]; simp
      · simp only [a]; field_simp; ring
    linarith

include hM hq hη hc hηM in
/-- `log w_T(i) ≥ log q_i + Σ_{t<T, i awake} (η_i r_t − 2 η_i² r_t²)` with `r_t = alg_t − c_t(i)`. -/
theorem log_mrW_ge (T : ℕ) (i : ι) :
    Real.log (q i) + ∑ t ∈ range T, (if aw t i = true then
        η i * (mrAlg q η aw c t - c t i) - 2 * η i ^ 2 * (mrAlg q η aw c t - c t i) ^ 2 else 0) ≤
      Real.log (mrW q η aw c T i) := by
  induction T with
  | zero => simp [mrW]
  | succ T ih =>
    rw [Finset.sum_range_succ]
    have hw := mrW_pos (aw := aw) hM hq hη hc hηM T i
    obtain ⟨h0, hMa⟩ := mrAlg_mem (aw := aw) hM hq hη hc hηM T
    simp only [mrW]
    split_ifs with hT
    · set x := η i * (mrAlg q η aw c T - c T i) with hx
      have hxge : -(1 / 2) ≤ x := by
        have h1 := (hc T i).2
        have := hηM i
        have hη0 := (hη i).le
        rw [hx]; nlinarith
      have hlog := log_one_add_ge hxge
      have e : mrW q η aw c T i * (1 + η i * (num η aw c (mrW q η aw c T) T /
          den η aw (mrW q η aw c T) T - c T i)) = mrW q η aw c T i * (1 + x) := rfl
      rw [e, Real.log_mul hw.ne' (by linarith)]
      have : 2 * η i ^ 2 * (mrAlg q η aw c T - c T i) ^ 2 = 2 * x ^ 2 := by rw [hx]; ring
      rw [this]
      linarith
    · simpa using ih

include hM hq hη hc hηM in
/-- **Regret of each specialist with its own rate**:
`Σ_{t<T, i awake} (alg_t − c_t(i)) ≤ log(Q/q_i)/η_i + 2 η_i Σ_{t<T, i awake} (alg_t − c_t(i))²`. -/
theorem mr_regret (T : ℕ) (i : ι) :
    ∑ t ∈ range T, (if aw t i = true then mrAlg q η aw c t - c t i else 0) ≤
      Real.log ((∑ j, q j) / q i) / η i +
        2 * η i * ∑ t ∈ range T, (if aw t i = true then (mrAlg q η aw c t - c t i) ^ 2 else 0) := by
  have hlog := log_mrW_ge (aw := aw) hM hq hη hc hηM T i
  have hle : mrW q η aw c T i ≤ ∑ j, q j := by
    rw [← sum_mrW (aw := aw) hM hq hη hc hηM T]
    exact Finset.single_le_sum (fun j _ => (mrW_pos (aw := aw) hM hq hη hc hηM T j).le) (Finset.mem_univ i)
  have hQ : 0 < ∑ j, q j := lt_of_lt_of_le (mrW_pos (aw := aw) hM hq hη hc hηM T i) hle
  have hlogle : Real.log (mrW q η aw c T i) ≤ Real.log (∑ j, q j) :=
    Real.log_le_log (mrW_pos (aw := aw) hM hq hη hc hηM T i) hle
  have hdiv : Real.log ((∑ j, q j) / q i) = Real.log (∑ j, q j) - Real.log (q i) :=
    Real.log_div hQ.ne' (hq i).ne'
  have hsplit : ∑ t ∈ range T, (if aw t i = true then
        η i * (mrAlg q η aw c t - c t i) - 2 * η i ^ 2 * (mrAlg q η aw c t - c t i) ^ 2 else 0) =
      η i * ∑ t ∈ range T, (if aw t i = true then mrAlg q η aw c t - c t i else 0) -
        2 * η i ^ 2 * ∑ t ∈ range T, (if aw t i = true then (mrAlg q η aw c t - c t i) ^ 2 else 0) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro t _; split_ifs <;> ring
  rw [hsplit] at hlog
  have hη0 := hη i
  rw [hdiv, div_add' _ _ _ hη0.ne', le_div_iff₀ hη0]
  nlinarith

end Basic

section Interval

open Pool.P0054 (dec dec_sum dec_dy dec_len ps sum_range_ite_eq)

variable {M : ℝ} (hM : 0 ≤ M) (hq : ∀ i, 0 < q i) (hη : ∀ i, 0 < η i) (hc : ∀ t i, 0 ≤ c t i ∧ c t i ≤ M)
  (hηM : ∀ i, η i * M ≤ 1 / 2)

include hM hq hη hc hηM in
/-- **Interval regret through dyadic specialists, each with its own rate.** If each dyadic piece `p` of
`[u, v)` has a specialist `spec p`, awake (among rounds `< T`) exactly on `p`, whose loss is the
comparator's `g` there, then
`Σ_{[u,v)} (alg − g) ≤ Σ_{p ∈ dec} (Λ/η_{spec p} + 2 η_{spec p} Σ_{t∈p} (alg_t − g_t)²)`. -/
theorem mr_interval_le (T L u v : ℕ) (huv : u ≤ v) (hv : v ≤ 2 ^ L) (hvT : v ≤ T)
    (spec : ℕ × ℕ → ι) (g : ℕ → ℝ)
    (haw : ∀ p ∈ dec L u v, ∀ t < T, aw t (spec p) = true ↔ p.1 ≤ t ∧ t < p.1 + 2 ^ p.2)
    (hg : ∀ p ∈ dec L u v, ∀ t, p.1 ≤ t → t < p.1 + 2 ^ p.2 → c t (spec p) = g t)
    {Λ : ℝ} (hΛ : ∀ p ∈ dec L u v, Real.log ((∑ j, q j) / q (spec p)) ≤ Λ) :
    ∑ t ∈ Ico u v, (mrAlg q η aw c t - g t) ≤
      ((dec L u v).map (fun p => Λ / η (spec p) +
        2 * η (spec p) * ps (fun t => (mrAlg q η aw c t - g t) ^ 2) p)).sum := by
  rw [dec_sum L u v huv hv]
  have hpiece : ∀ p ∈ dec L u v, ps (fun t => mrAlg q η aw c t - g t) p ≤
      Λ / η (spec p) + 2 * η (spec p) * ps (fun t => (mrAlg q η aw c t - g t) ^ 2) p := by
    intro p hp
    obtain ⟨-, -, hpv⟩ := dec_dy L u v hv p hp
    have hreg := mr_regret (aw := aw) hM hq hη hc hηM T (spec p)
    rw [sum_range_ite_eq T p.1 (p.1 + 2 ^ p.2) (by omega) (fun t => aw t (spec p) = true) (haw p hp),
      sum_range_ite_eq T p.1 (p.1 + 2 ^ p.2) (by omega) (fun t => aw t (spec p) = true) (haw p hp)] at hreg
    have e1 : ps (fun t => mrAlg q η aw c t - g t) p =
        ∑ t ∈ Ico p.1 (p.1 + 2 ^ p.2), (mrAlg q η aw c t - c t (spec p)) := by
      unfold ps; apply Finset.sum_congr rfl
      intro t ht; rw [Finset.mem_Ico] at ht; rw [hg p hp t ht.1 ht.2]
    have e2 : ps (fun t => (mrAlg q η aw c t - g t) ^ 2) p =
        ∑ t ∈ Ico p.1 (p.1 + 2 ^ p.2), (mrAlg q η aw c t - c t (spec p)) ^ 2 := by
      unfold ps; apply Finset.sum_congr rfl
      intro t ht; rw [Finset.mem_Ico] at ht; rw [hg p hp t ht.1 ht.2]
    rw [e1, e2]
    have : Real.log ((∑ j, q j) / q (spec p)) / η (spec p) ≤ Λ / η (spec p) :=
      div_le_div_of_nonneg_right (hΛ p hp) (hη _).le
    linarith
  have hsum : ∀ P : List (ℕ × ℕ), (∀ p ∈ P, p ∈ dec L u v) →
      (P.map (ps (fun t => mrAlg q η aw c t - g t))).sum ≤
        (P.map (fun p => Λ / η (spec p) +
          2 * η (spec p) * ps (fun t => (mrAlg q η aw c t - g t) ^ 2) p)).sum := by
    intro P hP
    induction P with
    | nil => simp
    | cons p P ih =>
      have h1 := hpiece p (hP p List.mem_cons_self)
      have h2 := ih (fun x hx => hP x (List.mem_cons_of_mem _ hx))
      simp only [List.map_cons, List.sum_cons]
      linarith
  exact hsum _ (fun p hp => hp)

/-- The level rate `η_k = min (1/(2M)) (√Λ / (2M √(2^k)))`. -/
noncomputable def lvRate (M Λ : ℝ) (k : ℕ) : ℝ := min (1 / (2 * M)) (Real.sqrt Λ / (2 * M * Real.sqrt (2 ^ k)))

lemma lvRate_pos {M Λ : ℝ} (hM : 0 < M) (hΛ : 0 < Λ) (k : ℕ) : 0 < lvRate M Λ k := by
  unfold lvRate; apply lt_min (by positivity); positivity

lemma lvRate_mul_le {M Λ : ℝ} (hM : 0 < M) (k : ℕ) : lvRate M Λ k * M ≤ 1 / 2 := by
  have : lvRate M Λ k ≤ 1 / (2 * M) := min_le_left _ _
  have h := mul_le_mul_of_nonneg_right this hM.le
  rw [show 1 / (2 * M) * M = 1 / 2 by field_simp] at h
  exact h

/-- One piece: `Λ/η_k + 2 η_k M² 2^k ≤ 3M (√(Λ 2^k) + Λ)`. -/
lemma piece_le {M Λ : ℝ} (hM : 0 < M) (hΛ : 0 < Λ) (k : ℕ) {V : ℝ} (hV : V ≤ M ^ 2 * 2 ^ k) :
    Λ / lvRate M Λ k + 2 * lvRate M Λ k * V ≤ 3 * M * (Real.sqrt (Λ * 2 ^ k) + Λ) := by
  have hη := lvRate_pos hM hΛ k
  have hV' : 2 * lvRate M Λ k * V ≤ 2 * lvRate M Λ k * (M ^ 2 * 2 ^ k) :=
    mul_le_mul_of_nonneg_left hV (by positivity)
  set N : ℝ := 2 ^ k with hN
  have hN0 : 0 < N := by positivity
  have hsN : 0 < Real.sqrt N := Real.sqrt_pos.2 hN0
  have hsΛ : 0 < Real.sqrt Λ := Real.sqrt_pos.2 hΛ
  have hsqN := Real.mul_self_sqrt hN0.le
  have hsqΛ := Real.mul_self_sqrt hΛ.le
  have hsΛN : Real.sqrt (Λ * N) = Real.sqrt Λ * Real.sqrt N := Real.sqrt_mul hΛ.le N
  rw [hsΛN]
  unfold lvRate at hV' ⊢
  rcases le_total (1 / (2 * M)) (Real.sqrt Λ / (2 * M * Real.sqrt N)) with h | h
  · -- long-rate cap binds: `√Λ ≥ √N`, i.e. `Λ ≥ N`
    rw [min_eq_left h] at hV' ⊢
    have hle : Real.sqrt N ≤ Real.sqrt Λ := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)] at h; nlinarith
    have hNΛ : N ≤ Λ := by nlinarith
    have e1 : Λ / (1 / (2 * M)) = 2 * M * Λ := by field_simp
    have e2 : 2 * (1 / (2 * M)) * (M ^ 2 * N) = M * N := by field_simp
    rw [e1]
    have := mul_nonneg hM.le (mul_nonneg hsΛ.le hsN.le)
    nlinarith
  · rw [min_eq_right h] at hV' ⊢
    have e1 : Λ / (Real.sqrt Λ / (2 * M * Real.sqrt N)) = 2 * M * (Real.sqrt Λ * Real.sqrt N) := by
      field_simp; nlinarith [hsqΛ]
    have e2 : 2 * (Real.sqrt Λ / (2 * M * Real.sqrt N)) * (M ^ 2 * N) = M * (Real.sqrt Λ * Real.sqrt N) := by
      field_simp; nlinarith [hsqN]
    rw [e1]
    have := mul_nonneg hM.le hΛ.le
    nlinarith

include hq hη hc hηM in
/-- **Length-adaptive interval regret.** With level rates `η_{spec p} = lvRate M Λ p.2` (each dyadic
level its own rate) and losses in `[0, M]`, the regret on any `[u, v)` is
`≤ (2L+1) · 3M (√(Λ (v − u)) + Λ)`, i.e. `Õ(M √(v − u))`, whatever `T`. -/
theorem mr_interval_sqrt (hM : 0 < M) (T L u v : ℕ) (huv : u ≤ v) (hv : v ≤ 2 ^ L) (hvT : v ≤ T)
    (spec : ℕ × ℕ → ι) (g : ℕ → ℝ)
    (haw : ∀ p ∈ dec L u v, ∀ t < T, aw t (spec p) = true ↔ p.1 ≤ t ∧ t < p.1 + 2 ^ p.2)
    (hg : ∀ p ∈ dec L u v, ∀ t, p.1 ≤ t → t < p.1 + 2 ^ p.2 → c t (spec p) = g t)
    {Λ : ℝ} (hΛ0 : 0 < Λ) (hΛ : ∀ p ∈ dec L u v, Real.log ((∑ j, q j) / q (spec p)) ≤ Λ)
    (hrate : ∀ p ∈ dec L u v, η (spec p) = lvRate M Λ p.2) :
    ∑ t ∈ Ico u v, (mrAlg q η aw c t - g t) ≤
      (2 * L + 1) * (3 * M * (Real.sqrt (Λ * (v - u : ℕ)) + Λ)) := by
  refine (mr_interval_le hM.le hq hη hc hηM T L u v huv hv hvT spec g haw hg hΛ).trans ?_
  set C := 3 * M * (Real.sqrt (Λ * (v - u : ℕ)) + Λ) with hC
  have hC0 : 0 ≤ C := by positivity
  have hpiece : ∀ p ∈ dec L u v, Λ / η (spec p) +
      2 * η (spec p) * ps (fun t => (mrAlg q η aw c t - g t) ^ 2) p ≤ C := by
    intro p hp
    obtain ⟨-, hup, hpv⟩ := dec_dy L u v hv p hp
    rw [hrate p hp]
    have hV : ps (fun t => (mrAlg q η aw c t - g t) ^ 2) p ≤ M ^ 2 * 2 ^ p.2 := by
      unfold ps
      calc ∑ t ∈ Ico p.1 (p.1 + 2 ^ p.2), (mrAlg q η aw c t - g t) ^ 2
          ≤ ∑ t ∈ Ico p.1 (p.1 + 2 ^ p.2), M ^ 2 := by
            apply Finset.sum_le_sum
            intro t ht; rw [Finset.mem_Ico] at ht
            rw [← hg p hp t ht.1 ht.2]
            obtain ⟨h0, h1⟩ := mrAlg_mem (aw := aw) hM.le hq hη hc hηM t
            have := hc t (spec p)
            have hab : |mrAlg q η aw c t - c t (spec p)| ≤ M := by rw [abs_le]; constructor <;> linarith
            calc (mrAlg q η aw c t - c t (spec p)) ^ 2 = |mrAlg q η aw c t - c t (spec p)| ^ 2 := (sq_abs _).symm
              _ ≤ M ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hab 2
        _ = M ^ 2 * 2 ^ p.2 := by simp [mul_comm]
    refine (piece_le hM hΛ0 p.2 hV).trans ?_
    have hlen : ((2 : ℝ) ^ p.2) ≤ ((v - u : ℕ) : ℝ) := by
      have : 2 ^ p.2 ≤ v - u := by omega
      exact_mod_cast this
    have : Real.sqrt (Λ * 2 ^ p.2) ≤ Real.sqrt (Λ * (v - u : ℕ)) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hlen hΛ0.le)
    rw [hC]; gcongr
  have hsum : ∀ P : List (ℕ × ℕ), (∀ p ∈ P, p ∈ dec L u v) →
      (P.map (fun p => Λ / η (spec p) +
        2 * η (spec p) * ps (fun t => (mrAlg q η aw c t - g t) ^ 2) p)).sum ≤ P.length * C := by
    intro P hP
    induction P with
    | nil => simp
    | cons p P ih =>
      have h1 := hpiece p (hP p List.mem_cons_self)
      have h2 := ih (fun x hx => hP x (List.mem_cons_of_mem _ hx))
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ]
      linarith
  refine (hsum _ (fun p hp => hp)).trans ?_
  have hlen : ((dec L u v).length : ℝ) ≤ 2 * L + 1 := by exact_mod_cast dec_len L u v
  exact mul_le_mul_of_nonneg_right hlen hC0

end Interval

end Pool.P0130
