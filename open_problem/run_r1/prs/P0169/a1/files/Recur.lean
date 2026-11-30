import Pool.Prelude

/-!
# The self-recursion of P0150 (§4), abstract analytic core

If a family of regret bounds `R k` satisfies, for every admissible subsampling rate `q ∈ (0, q₀]`,
`R (k+1) m ≤ C·√(n m / q) + K·R k (q m)`, and every `R k m ≤ m` (regret ≤ horizon), then
`R k m ≤ A·√(n m)·(m/n)^(ε k)` for all `m ≥ n`, with `ε k = 1/(2^(k+2) − 2)` and ONE constant `A`
(no compounding over levels).
-/

namespace Pool.P0169

open Real

/-- The exponent sequence `ε k = 1/(2^(k+2) − 2)`: `1/2, 1/6, 1/14, …`. -/
noncomputable def eps (k : ℕ) : ℝ := 1 / ((2:ℝ) ^ (k + 2) - 2)

lemma two_pow_ge (k : ℕ) : (4:ℝ) ≤ (2:ℝ) ^ (k + 2) := by
  have : (2:ℝ) ^ 2 ≤ (2:ℝ) ^ (k + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  norm_num at this; linarith

lemma eps_pos (k : ℕ) : 0 < eps k := by
  unfold eps; have := two_pow_ge k; apply div_pos one_pos; linarith

lemma eps_le_half (k : ℕ) : eps k ≤ 1 / 2 := by
  unfold eps; have := two_pow_ge k
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith

lemma eps_zero : eps 0 = 1 / 2 := by unfold eps; norm_num

lemma eps_succ (k : ℕ) : eps (k + 1) = eps k / (2 * (1 + eps k)) := by
  unfold eps
  have h4 := two_pow_ge k
  have hd : (2:ℝ) ^ (k + 2) - 2 ≠ 0 := by linarith
  rw [show k + 1 + 2 = (k + 2) + 1 by ring, pow_succ]
  field_simp
  ring

/-- The algebraic heart of one recursion step. -/
lemma step_alg {C K A lam r e : ℝ} (hC : 0 < C) (hK : 0 < K) (hA : 0 < A) (hlam : lam = C / (K * A))
    (hlam1 : lam ≤ 1) (hr : 0 < r) (he : 0 ≤ e) (h4 : 4 * C * K ≤ A) :
    let d := e / (1 + e)
    C * (lam * r ^ (-d)) ^ (-(1/2:ℝ)) + K * A * ((lam * r ^ (-d)) ^ ((1/2:ℝ)) *
      (lam * r ^ (-d) * r) ^ e) ≤ A * r ^ (d / 2) := by
  intro d
  have hl : 0 < lam := by rw [hlam]; positivity
  have hrd : 0 < r ^ (-d) := rpow_pos_of_pos hr _
  have hd1 : d * (1 + e) = e := by
    simp only [d]; field_simp
  -- rewrite the powers
  have e1 : (lam * r ^ (-d)) ^ (-(1/2:ℝ)) = lam ^ (-(1/2:ℝ)) * r ^ (d / 2) := by
    rw [mul_rpow hl.le hrd.le, ← rpow_mul hr.le]; congr 2; ring
  have e2 : (lam * r ^ (-d)) ^ ((1/2:ℝ)) * (lam * r ^ (-d) * r) ^ e
      = (lam ^ ((1/2:ℝ)) * lam ^ e) * r ^ (d / 2) := by
    rw [mul_rpow hl.le hrd.le, ← rpow_mul hr.le, mul_assoc lam, ← rpow_add_one hr.ne',
      mul_rpow hl.le (rpow_pos_of_pos hr _).le, ← rpow_mul hr.le]
    have : r ^ (-d * (1 / 2)) * r ^ ((-d + 1) * e) = r ^ (d / 2) := by
      rw [← rpow_add hr]; congr 1; nlinarith [hd1]
    calc lam ^ ((1/2:ℝ)) * r ^ (-d * (1 / 2)) * (lam ^ e * r ^ ((-d + 1) * e))
        = (lam ^ ((1/2:ℝ)) * lam ^ e) * (r ^ (-d * (1 / 2)) * r ^ ((-d + 1) * e)) := by ring
      _ = _ := by rw [this]
  rw [e1, e2]
  have hle : lam ^ e ≤ 1 := rpow_le_one hl.le hlam1 he
  have hr2 : 0 < r ^ (d / 2) := rpow_pos_of_pos hr _
  -- C·λ^{-1/2} = √(CKA) and K·A·λ^{1/2} = √(CKA)
  have hs1 : C * lam ^ (-(1/2:ℝ)) = sqrt (C * K * A) := by
    rw [rpow_neg hl.le, ← sqrt_eq_rpow, hlam, sqrt_div' _ (by positivity : (0:ℝ) ≤ K * A)]
    have hCs : 0 < sqrt C := sqrt_pos.2 hC
    have hKA : 0 < sqrt (K * A) := sqrt_pos.2 (by positivity)
    rw [inv_div, mul_div_assoc', show C * sqrt (K * A) = sqrt C * sqrt C * sqrt (K * A) by
      rw [mul_self_sqrt hC.le]]
    rw [show C * K * A = C * (K * A) by ring, sqrt_mul hC.le]
    field_simp
  have hs2 : K * A * lam ^ ((1/2:ℝ)) = sqrt (C * K * A) := by
    rw [← sqrt_eq_rpow, hlam, sqrt_div' _ (by positivity : (0:ℝ) ≤ K * A)]
    have hKA : 0 < sqrt (K * A) := sqrt_pos.2 (by positivity)
    have hsq2 : sqrt (K * A) * sqrt (K * A) = K * A := mul_self_sqrt (by positivity)
    rw [show C * K * A = C * (K * A) by ring, sqrt_mul hC.le]
    rw [div_eq_mul_inv]
    calc K * A * (sqrt C * (sqrt (K * A))⁻¹)
        = sqrt C * ((sqrt (K * A) * sqrt (K * A)) * (sqrt (K * A))⁻¹) := by rw [hsq2]; ring
      _ = sqrt C * sqrt (K * A) := by rw [mul_assoc, mul_inv_cancel₀ hKA.ne', mul_one]
  have hsq : 2 * sqrt (C * K * A) ≤ A := by
    have h0 : 0 ≤ sqrt (C * K * A) := sqrt_nonneg _
    have hsq' : sqrt (C * K * A) * sqrt (C * K * A) = C * K * A :=
      mul_self_sqrt (by positivity)
    nlinarith [hsq']
  calc C * (lam ^ (-(1/2:ℝ)) * r ^ (d / 2)) + K * A * ((lam ^ ((1/2:ℝ)) * lam ^ e) * r ^ (d / 2))
      ≤ C * (lam ^ (-(1/2:ℝ)) * r ^ (d / 2)) + K * A * (lam ^ ((1/2:ℝ)) * r ^ (d / 2)) := by
        have hl2 : 0 ≤ lam ^ ((1/2:ℝ)) := (rpow_pos_of_pos hl _).le
        gcongr
        calc lam ^ ((1/2:ℝ)) * lam ^ e ≤ lam ^ ((1/2:ℝ)) * 1 := by gcongr
          _ = lam ^ ((1/2:ℝ)) := mul_one _
    _ = (C * lam ^ (-(1/2:ℝ)) + K * A * lam ^ ((1/2:ℝ))) * r ^ (d / 2) := by ring
    _ = (2 * sqrt (C * K * A)) * r ^ (d / 2) := by rw [hs1, hs2]; ring
    _ ≤ A * r ^ (d / 2) := by gcongr

/-- The uniform constant. -/
noncomputable def Aconst (C K q0 : ℝ) : ℝ := max (max (4 * C * K) (C / (K * q0))) (max ((K / C) ^ 3) 1)

lemma sqrt_nm_mul (n m q : ℝ) (hn : 0 < n) (hm : 0 < m) (hq : 0 < q) :
    sqrt (n * m / q) = sqrt (n * m) * q ^ (-(1/2:ℝ)) := by
  rw [sqrt_div' _ hq.le, rpow_neg hq.le, ← sqrt_eq_rpow, div_eq_mul_inv]

lemma sqrt_nqm (n m q : ℝ) (hn : 0 < n) (hm : 0 < m) (hq : 0 < q) :
    sqrt (n * (q * m)) = sqrt (n * m) * q ^ ((1/2:ℝ)) := by
  rw [show n * (q * m) = (n * m) * q by ring, sqrt_mul (by positivity), sqrt_eq_rpow q]

/-- The subsampling rate chosen at depth `k+1` and horizon `m`:
`q = λ·(m/n)^(−ε_k/(1+ε_k))` with `λ = C/(K·A)`. -/
noncomputable def qOpt (n C K q0 : ℝ) (k : ℕ) (m : ℝ) : ℝ :=
  C / (K * Aconst C K q0) * (m / n) ^ (-(eps k / (1 + eps k)))

lemma Aconst_props {C K q0 : ℝ} (hC : 0 < C) (hK : 0 < K) (hq0 : 0 < q0) :
    1 ≤ Aconst C K q0 ∧ 4 * C * K ≤ Aconst C K q0 ∧ C / (K * q0) ≤ Aconst C K q0 ∧
      (K / C) ^ 3 ≤ Aconst C K q0 :=
  ⟨le_trans (le_max_right _ _) (le_max_right _ _), le_trans (le_max_left _ _) (le_max_left _ _),
    le_trans (le_max_right _ _) (le_max_left _ _), le_trans (le_max_left _ _) (le_max_right _ _)⟩

/-- `qOpt` is admissible: `0 < q ≤ q₀`, and for large horizons (`√(m/n) > A`) the inner horizon
`q·m` is still `≥ n`. -/
lemma qOpt_spec {n C K q0 : ℝ} (hn : 0 < n) (hC : 0 < C) (hK : 0 < K) (hq0 : 0 < q0)
    (hq01 : q0 ≤ 1) (k : ℕ) {m : ℝ} (hm : n ≤ m) (hlarge : Aconst C K q0 < sqrt (m / n)) :
    0 < qOpt n C K q0 k m ∧ qOpt n C K q0 k m ≤ q0 ∧ n ≤ qOpt n C K q0 k m * m := by
  obtain ⟨hA1, hA4, hAq, hA3⟩ := Aconst_props (q0 := q0) hC hK hq0
  set A := Aconst C K q0
  have hApos : 0 < A := by linarith
  have hm0 : 0 < m := lt_of_lt_of_le hn hm
  set r := m / n with hr
  have hr1 : 1 ≤ r := by rw [hr, le_div_iff₀ hn]; linarith
  have hr0 : 0 < r := by linarith
  set lam := C / (K * A) with hlam
  have hlam0 : 0 < lam := by positivity
  have hlamq : lam ≤ q0 := by
    rw [hlam, div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at hAq
    nlinarith
  set e := eps k
  have he0 : 0 < e := eps_pos k
  have he2 : e ≤ 1 / 2 := eps_le_half k
  set d := e / (1 + e) with hd
  have hd0 : 0 ≤ d := by positivity
  have hd3 : d ≤ 1 / 3 := by rw [hd, div_le_iff₀ (by linarith)]; linarith
  have hqdef : qOpt n C K q0 k m = lam * r ^ (-d) := rfl
  rw [hqdef]
  have hrd : 0 < r ^ (-d) := rpow_pos_of_pos hr0 _
  have hrd1 : r ^ (-d) ≤ 1 := rpow_le_one_of_one_le_of_nonpos hr1 (by linarith)
  refine ⟨by positivity, ?_, ?_⟩
  · calc lam * r ^ (-d) ≤ lam * 1 := mul_le_mul_of_nonneg_left hrd1 hlam0.le
      _ = lam := mul_one _
      _ ≤ q0 := hlamq
  · have hlarge' : (K * A / C) ^ ((3/4:ℝ)) ≤ A := by
      have hKC : 0 < K / C := by positivity
      have h1 : (K * A / C) ^ ((3/4:ℝ)) = (K / C) ^ ((3/4:ℝ)) * A ^ ((3/4:ℝ)) := by
        rw [show K * A / C = (K / C) * A by ring, mul_rpow hKC.le hApos.le]
      have h2 : (K / C) ^ ((3/4:ℝ)) ≤ A ^ ((1/4:ℝ)) := by
        have : ((K / C) ^ ((3/4:ℝ))) ^ (4:ℝ) ≤ (A ^ ((1/4:ℝ))) ^ (4:ℝ) := by
          rw [← rpow_mul hKC.le, ← rpow_mul hApos.le]
          norm_num
          exact_mod_cast hA3
        exact (rpow_le_rpow_iff (by positivity) (by positivity) (by norm_num)).1 this
      rw [h1]
      calc (K / C) ^ ((3/4:ℝ)) * A ^ ((3/4:ℝ)) ≤ A ^ ((1/4:ℝ)) * A ^ ((3/4:ℝ)) := by gcongr
        _ = A := by rw [← rpow_add hApos]; norm_num
    have hlinv : lam⁻¹ = K * A / C := by rw [hlam, inv_div]
    have hsr : lam⁻¹ ^ ((3/4:ℝ)) < sqrt r := by rw [hlinv]; linarith
    have hr32 : lam⁻¹ ^ ((3/2:ℝ)) < r := by
      have := mul_self_lt_mul_self (by positivity) hsr
      rw [mul_self_sqrt hr0.le, ← rpow_add (by positivity)] at this
      norm_num at this; exact this
    have hqr_eq : lam * r ^ (-d) * r = lam * r ^ (1 - d) := by
      rw [mul_assoc, show (1 - d) = -d + 1 by ring, rpow_add_one hr0.ne']
    have hr23 : r ^ ((2/3:ℝ)) ≤ r ^ (1 - d) := rpow_le_rpow_of_exponent_le hr1 (by linarith)
    have hl23 : lam⁻¹ ≤ r ^ ((2/3:ℝ)) := by
      have h := rpow_le_rpow (by positivity) hr32.le (by norm_num : (0:ℝ) ≤ 2/3)
      rw [← rpow_mul (by positivity)] at h; norm_num at h; exact h
    have hqr : 1 ≤ lam * r ^ (-d) * r := by
      rw [hqr_eq]
      calc (1:ℝ) = lam * lam⁻¹ := (mul_inv_cancel₀ hlam0.ne').symm
        _ ≤ lam * r ^ (1 - d) := by gcongr; linarith
    have : lam * r ^ (-d) * m = n * (lam * r ^ (-d) * r) := by rw [hr]; field_simp
    rw [this]; nlinarith

/-- **The recursion bound.** Suppose every `R k m ≤ m` (regret ≤ horizon) and, at depth `k+1` and every
horizon `m ≥ n` with `√(m/n) > A`, the design run with the subsampling rate `q = qOpt k m` satisfies
`R (k+1) m ≤ C·√(n m/q) + K·R k (q m)`. Then `R k m ≤ A·√(n m)·(m/n)^(ε k)` for every `m ≥ n`, with the
single constant `A = Aconst C K q₀` (constants do not compound over levels). -/
theorem recursion_bound (n C K q0 : ℝ) (hn : 0 < n) (hC : 0 < C) (hK : 0 < K) (hq0 : 0 < q0)
    (hq01 : q0 ≤ 1) (R : ℕ → ℝ → ℝ) (htriv : ∀ k m, 0 ≤ m → R k m ≤ m)
    (hstep : ∀ k m, n ≤ m → Aconst C K q0 < sqrt (m / n) →
      R (k + 1) m ≤ C * sqrt (n * m / qOpt n C K q0 k m) + K * R k (qOpt n C K q0 k m * m)) :
    ∀ k m, n ≤ m → R k m ≤ Aconst C K q0 * sqrt (n * m) * (m / n) ^ (eps k) := by
  obtain ⟨hA1, hA4, hAq, hA3⟩ := Aconst_props (q0 := q0) hC hK hq0
  set A := Aconst C K q0 with hAdef
  have hApos : 0 < A := by linarith
  have small : ∀ k m, n ≤ m → sqrt (m / n) ≤ A →
      R k m ≤ A * sqrt (n * m) * (m / n) ^ (eps k) := by
    intro k m hm hsr
    have hm0 : 0 < m := lt_of_lt_of_le hn hm
    have hr1 : 1 ≤ m / n := by rw [le_div_iff₀ hn]; linarith
    have hm_eq : m = sqrt (n * m) * sqrt (m / n) := by
      rw [← sqrt_mul (by positivity), show n * m * (m / n) = m * m by field_simp]
      exact (sqrt_mul_self hm0.le).symm
    have hre : 1 ≤ (m / n) ^ (eps k) := one_le_rpow hr1 (eps_pos k).le
    calc R k m ≤ m := htriv k m hm0.le
      _ = sqrt (n * m) * sqrt (m / n) := hm_eq
      _ ≤ sqrt (n * m) * (A * 1) := by gcongr; linarith
      _ ≤ sqrt (n * m) * (A * (m / n) ^ (eps k)) := by gcongr
      _ = A * sqrt (n * m) * (m / n) ^ (eps k) := by ring
  intro k
  induction k with
  | zero =>
    intro m hm
    have hm0 : 0 < m := lt_of_lt_of_le hn hm
    have hid : sqrt (n * m) * (m / n) ^ (eps 0) = m := by
      rw [eps_zero, ← sqrt_eq_rpow, ← sqrt_mul (by positivity),
        show n * m * (m / n) = m * m by field_simp]
      exact sqrt_mul_self hm0.le
    calc R 0 m ≤ m := htriv 0 m hm0.le
      _ ≤ A * m := by nlinarith
      _ = A * sqrt (n * m) * (m / n) ^ (eps 0) := by rw [mul_assoc, hid]
  | succ k ih =>
    intro m hm
    by_cases hsm : sqrt (m / n) ≤ A
    · exact small (k + 1) m hm hsm
    push_neg at hsm
    obtain ⟨hq0', hqq0, hqm⟩ := qOpt_spec hn hC hK hq0 hq01 k hm hsm
    have hm0 : 0 < m := lt_of_lt_of_le hn hm
    have hsucc0 : eps (k + 1) = (eps k / (1 + eps k)) / 2 := by
      rw [eps_succ]; have : (1:ℝ) + eps k ≠ 0 := by linarith [eps_pos k]
      field_simp
    set q := qOpt n C K q0 k m with hqd
    set r := m / n with hr
    have hr0 : 0 < r := by positivity
    set lam := C / (K * A) with hlam
    have hlam1 : lam ≤ 1 := by
      have h1 := (div_le_iff₀ (by positivity : (0:ℝ) < K * q0)).1 hAq
      have h2 : A * (K * q0) ≤ A * K := by
        have : K * q0 ≤ K := by nlinarith
        exact mul_le_mul_of_nonneg_left this hApos.le
      rw [hlam, div_le_one (by positivity)]; nlinarith
    set e := eps k
    set d := e / (1 + e) with hd
    have hqeq : q = lam * r ^ (-d) := rfl
    have hR := hstep k m hm hsm
    have hih := ih (q * m) hqm
    have hqmn : q * m / n = q * r := by rw [hr]; ring
    rw [hqmn, sqrt_nqm n m q hn hm0 hq0'] at hih
    rw [sqrt_nm_mul n m q hn hm0 hq0'] at hR
    have halg := step_alg (r := r) (e := e) hC hK hApos hlam hlam1 hr0 (eps_pos k).le hA4
    simp only at halg
    rw [← hqeq] at halg
    have hsucc : eps (k + 1) = d / 2 := by rw [hsucc0, hd]
    rw [hsucc]
    calc R (k + 1) m ≤ C * (sqrt (n * m) * q ^ (-(1/2:ℝ))) + K * R k (q * m) := hR
      _ ≤ C * (sqrt (n * m) * q ^ (-(1/2:ℝ))) +
            K * (A * (sqrt (n * m) * q ^ ((1/2:ℝ))) * (q * r) ^ e) := by gcongr
      _ = sqrt (n * m) * (C * q ^ (-(1/2:ℝ)) + K * A * (q ^ ((1/2:ℝ)) * (q * r) ^ e)) := by ring
      _ ≤ sqrt (n * m) * (A * r ^ (d / 2)) := by gcongr
      _ = A * sqrt (n * m) * r ^ (d / 2) := by ring

/-- The "for every admissible `q`" form implies the hypothesis of `recursion_bound`. -/
theorem recursion_bound_forall (n C K q0 : ℝ) (hn : 0 < n) (hC : 0 < C) (hK : 0 < K) (hq0 : 0 < q0)
    (hq01 : q0 ≤ 1) (R : ℕ → ℝ → ℝ) (htriv : ∀ k m, 0 ≤ m → R k m ≤ m)
    (hstep : ∀ k m q, n ≤ m → 0 < q → q ≤ q0 →
      R (k + 1) m ≤ C * sqrt (n * m / q) + K * R k (q * m)) :
    ∀ k m, n ≤ m → R k m ≤ Aconst C K q0 * sqrt (n * m) * (m / n) ^ (eps k) :=
  recursion_bound n C K q0 hn hC hK hq0 hq01 R htriv fun k m hm hl =>
    let h := qOpt_spec hn hC hK hq0 hq01 k hm hl
    hstep k m _ hm h.1 h.2.1

/-- At depth `k` with `2^(k+1) ≥ log₂ (T/n)`, the bound is within a factor `2` of `A·√(nT)`. -/
theorem depth_bound (n T : ℝ) (k : ℕ) (hn : 0 < n) (hT : n ≤ T)
    (hk : Real.logb 2 (T / n) ≤ (2:ℝ) ^ (k + 1)) : (T / n) ^ (eps k) ≤ 2 := by
  have hr1 : 1 ≤ T / n := by rw [le_div_iff₀ hn]; linarith
  have hr0 : 0 < T / n := by linarith
  have h4 := two_pow_ge k
  have hepsle : eps k ≤ 1 / (2:ℝ) ^ (k + 1) := by
    unfold eps
    rw [div_le_div_iff₀ (by linarith) (by positivity)]
    have e1 : (2:ℝ) ^ (k + 2) = 2 * 2 ^ (k + 1) := by ring
    have e2 : (2:ℝ) ≤ 2 ^ (k + 1) := by
      have : (2:ℝ) ^ 1 ≤ (2:ℝ) ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      simpa using this
    rw [e1]; linarith
  calc (T / n) ^ (eps k) ≤ (T / n) ^ (1 / (2:ℝ) ^ (k + 1)) :=
        rpow_le_rpow_of_exponent_le hr1 hepsle
    _ = 2 ^ (Real.logb 2 (T / n) * (1 / (2:ℝ) ^ (k + 1))) := by
        rw [rpow_mul (by norm_num), rpow_logb (by norm_num) (by norm_num) hr0]
    _ ≤ 2 ^ (1:ℝ) := by
        apply rpow_le_rpow_of_exponent_le (by norm_num)
        rw [mul_one_div, div_le_one (by positivity)]; exact hk
    _ = 2 := rpow_one 2

end Pool.P0169
