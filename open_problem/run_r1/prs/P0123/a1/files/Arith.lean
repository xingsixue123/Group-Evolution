import Pool.P0123.Params

/-!
# Arithmetic: `Bnd n T ≤ 2·10⁸·k¹⁵·√(n·NE)`

Polynomial bounds in `k` for every parameter (`log_N_le`, `log_spec_le`, `s0_le`, `m2_le`, `K_le`, `Mq_le`,
`kk_le`, `M0_le`, `S_le`, `Ns_le`), the failure terms (`delta_small` via P0079's `delta_le`, `exp_s0_small`,
`fail_le`), and **`Bnd_le`**.
-/

open Finset Real Pool.P0001 Pool.P0015 Pool.P0104 Pool.P0113

namespace Pool.P0123

section Bounds

variable {n T : ℕ}

theorem kT_ge (h2 : 2 ≤ T) : 2 ≤ kT T := by
  unfold kT; have : 1 ≤ Nat.log 2 T := Nat.le_log_of_pow_le (by norm_num) (by simpa using h2); omega

theorem succ_le_two_pow (k : ℕ) : k + 1 ≤ 2 ^ k := Nat.lt_two_pow_self

theorem Df_le (n T : ℕ) : Df n T ≤ kT T + 1 := by unfold Df; omega

theorem n_lt_NE (hnT : n ≤ T) : n < NEf T := lt_of_le_of_lt hnT (T_lt_NE T)

/-- `N + 1 ≤ 2^{3k}`. -/
theorem Nf_succ_le (hnT : n ≤ T) : Nf n T + 1 ≤ 2 ^ (3 * kT T) := by
  have h1 : Df n T ≤ 2 ^ kT T := (Df_le n T).trans (succ_le_two_pow _)
  have h2 : n + 1 ≤ 2 ^ kT T := n_lt_NE hnT
  have e : 2 ^ (3 * kT T) = 2 ^ kT T * 2 ^ kT T * 2 ^ kT T := by rw [← pow_add, ← pow_add]; ring_nf
  rw [e]
  unfold Nf NEf
  have hpos : 0 < 2 ^ kT T := pow_pos two_pos _
  have := Nat.mul_le_mul_left (2 ^ kT T) (Nat.mul_le_mul h1 (Nat.le_sub_one_of_lt h2))
  have h3 : 2 ^ kT T * (2 ^ kT T * (2 ^ kT T - 1)) + 1 ≤ 2 ^ kT T * 2 ^ kT T * 2 ^ kT T := by
    have : 1 ≤ 2 ^ kT T * 2 ^ kT T := Nat.one_le_iff_ne_zero.2 (by positivity)
    zify [Nat.one_le_iff_ne_zero.2 (show 2 ^ kT T ≠ 0 by positivity)]
    push_cast; nlinarith
  omega

theorem log2_le : Real.log 2 ≤ 7 / 10 := by
  have := Real.log_two_lt_d9; linarith

theorem log_pow2_le (m : ℕ) : Real.log ((2 : ℝ) ^ m) ≤ 7 / 10 * m := by
  rw [Real.log_pow]; have := log2_le; nlinarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]

theorem log_N_le (hnT : n ≤ T) : Real.log ((Nf n T : ℝ) + 1) ≤ 3 * kT T := by
  have h := Nf_succ_le hnT
  have hpos : (0 : ℝ) < (Nf n T : ℝ) + 1 := by positivity
  calc Real.log ((Nf n T : ℝ) + 1) ≤ Real.log ((2 : ℝ) ^ (3 * kT T)) :=
        Real.log_le_log hpos (by exact_mod_cast h)
    _ ≤ 7 / 10 * ((3 * kT T : ℕ) : ℝ) := log_pow2_le _
    _ ≤ 3 * kT T := by push_cast; nlinarith [(Nat.cast_nonneg (kT T) : (0:ℝ) ≤ _)]

end Bounds

section Bounds2

variable {n T : ℕ}

theorem two_pow_ge (k : ℕ) (hk : 2 ≤ k) : k + 2 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih => rw [pow_succ]; omega

theorem card_spec (n T : ℕ) :
    Fintype.card (Pool.P0089.Spec (Cpy n T) (kT T)) = Nf n T * ((kT T + 1) * 2 ^ kT T) := by
  simp [Pool.P0089.Spec, Fintype.card_prod, Fintype.card_fin]

theorem log_spec_le [NeZero n] (hn : 1 ≤ n) (hnT : n ≤ T) :
    Real.log (Fintype.card (Pool.P0089.Spec (Cpy n T) (kT T))) ≤ 4 * kT T := by
  rw [card_spec]
  have h1 := Nf_succ_le hnT
  have h2 := succ_le_two_pow (kT T)
  have hle : Nf n T * ((kT T + 1) * 2 ^ kT T) ≤ 2 ^ (5 * kT T) := by
    have e : 2 ^ (5 * kT T) = 2 ^ (3 * kT T) * (2 ^ kT T * 2 ^ kT T) := by
      rw [← pow_add, ← pow_add]; ring_nf
    rw [e]
    exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul h2 le_rfl)
  have hpos : (0 : ℝ) < (Nf n T * ((kT T + 1) * 2 ^ kT T) : ℕ) := by
    have := Nf_pos hn hnT; positivity
  calc Real.log ((Nf n T * ((kT T + 1) * 2 ^ kT T) : ℕ) : ℝ) ≤ Real.log ((2 : ℝ) ^ (5 * kT T)) :=
        Real.log_le_log hpos (by exact_mod_cast hle)
    _ ≤ 7 / 10 * ((5 * kT T : ℕ) : ℝ) := log_pow2_le _
    _ ≤ 4 * kT T := by push_cast; nlinarith [(Nat.cast_nonneg (kT T) : (0:ℝ) ≤ _)]

theorem NED_succ_le (h2 : 2 ≤ T) : NEf T * Df n T + 1 ≤ 2 ^ (2 * kT T) := by
  have hk := kT_ge h2
  have h3 := two_pow_ge (kT T) hk
  have h4 := Df_le n T
  have e : 2 ^ (2 * kT T) = 2 ^ kT T * 2 ^ kT T := by rw [← pow_add]; ring_nf
  rw [e]; unfold NEf
  have : 2 ^ kT T * Df n T + 1 ≤ 2 ^ kT T * (kT T + 2) := by
    have : 1 ≤ 2 ^ kT T := Nat.one_le_two_pow
    nlinarith
  exact this.trans (Nat.mul_le_mul_left _ h3)

theorem log_NED_le (h2 : 2 ≤ T) : Real.log ((NEf T * Df n T : ℕ) + 1 : ℝ) ≤ 7 / 5 * kT T := by
  have h := NED_succ_le (n := n) h2
  have hpos : (0 : ℝ) < ((NEf T * Df n T : ℕ) : ℝ) + 1 := by positivity
  calc Real.log (((NEf T * Df n T : ℕ) : ℝ) + 1) ≤ Real.log ((2 : ℝ) ^ (2 * kT T)) :=
        Real.log_le_log hpos (by exact_mod_cast h)
    _ ≤ 7 / 10 * ((2 * kT T : ℕ) : ℝ) := log_pow2_le _
    _ = 7 / 5 * kT T := by push_cast; ring

theorem s0_le (h2 : 2 ≤ T) : (s0f n T : ℝ) ≤ 4 * kT T := by
  have hk : (2 : ℝ) ≤ kT T := by exact_mod_cast kT_ge h2
  unfold s0f
  have hl := log_NED_le (n := n) h2
  have hl0 : 0 ≤ Real.log ((NEf T : ℝ) * Df n T + 1) := Real.log_nonneg (by
    have : (0 : ℝ) ≤ (NEf T : ℝ) * Df n T := by positivity
    linarith)
  push_cast at hl ⊢
  have := Nat.ceil_lt_add_one (show 0 ≤ 2 * Real.log ((NEf T : ℝ) * Df n T + 1) by linarith)
  linarith

theorem s0_ge (n T : ℕ) : 2 * Real.log ((NEf T : ℝ) * Df n T + 1) + 1 ≤ s0f n T := by
  unfold s0f; push_cast; linarith [Nat.le_ceil (2 * Real.log ((NEf T : ℝ) * Df n T + 1))]

theorem m2_le (h2 : 2 ≤ T) : (m2f n T : ℝ) ≤ 5 * (kT T : ℝ) ^ 2 := by
  have hk := kT_ge h2
  have hlog := Nat.log_le_self 2 (Df n T * Lvf T + 1)
  have hD := Df_le n T
  have h : m2f n T ≤ 5 * kT T ^ 2 := by
    unfold m2f Lvf
    have : Df n T * (kT T + 2) ≤ (kT T + 1) * (kT T + 2) := Nat.mul_le_mul_right _ hD
    unfold Lvf at hlog
    nlinarith
  exact_mod_cast h

theorem K_le (h2 : 2 ≤ T) : (Kf n T : ℝ) ≤ 40 * (kT T : ℝ) ^ 3 := by
  have hk : (2 : ℝ) ≤ kT T := by exact_mod_cast kT_ge h2
  have hm := m2_le (n := n) h2
  have hR : (Rf T : ℝ) ≤ 2 * kT T := by unfold Rf; push_cast; linarith
  unfold Kf; push_cast
  have hm0 : (0 : ℝ) ≤ m2f n T := Nat.cast_nonneg _
  have hR0 : (0 : ℝ) ≤ Rf T := Nat.cast_nonneg _
  calc 4 * (Rf T : ℝ) * m2f n T ≤ 4 * (2 * kT T) * (5 * kT T ^ 2) := by gcongr
    _ = 40 * kT T ^ 3 := by ring

theorem Mq_le (h2 : 2 ≤ T) (hn : 1 ≤ n) (hnT : n ≤ T) :
    4 * (Kf n T : ℝ) * Df n T * (kT T + 1) ≤ 640 * (kT T : ℝ) ^ 5 := by
  have hk : (2 : ℝ) ≤ kT T := by exact_mod_cast kT_ge h2
  have hK := K_le (n := n) h2
  have hD : (Df n T : ℝ) ≤ 2 * kT T := by
    have := Df_le n T; have : (Df n T : ℝ) ≤ kT T + 1 := by exact_mod_cast this
    linarith
  have hK0 : (0 : ℝ) ≤ Kf n T := Nat.cast_nonneg _
  have hD0 : (0 : ℝ) ≤ Df n T := Nat.cast_nonneg _
  calc 4 * (Kf n T : ℝ) * Df n T * (kT T + 1) ≤ 4 * (40 * kT T ^ 3) * (2 * kT T) * (2 * kT T) := by
        gcongr; linarith
    _ = 640 * kT T ^ 5 := by ring

end Bounds2

section Bounds3

variable {n T : ℕ}

theorem kk_le (h2 : 2 ≤ T) (hn : 1 ≤ n) (hnT : n ≤ T) : (kkf n T : ℝ) ≤ 10241 * (kT T : ℝ) ^ 7 := by
  have hk : (2 : ℝ) ≤ kT T := by exact_mod_cast kT_ge h2
  have hq := qf_le hn hnT
  have hq0 := qf_pos hn hnT
  have hMq := Mq_le h2 hn hnT
  have hlogN := log_N_le hnT
  have hR : (Rf T : ℝ) = kT T + 2 := by unfold Rf; push_cast; ring
  have hlogR : Real.log (2 * (Rf T : ℝ)) ≤ 2 * Rf T := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * Rf T by rw [hR]; positivity); linarith
  set x : ℝ := (Rf T + 4) * Real.log (Nf n T + 1) + Real.log (2 * Rf T) with hx
  have hlog0 : 0 ≤ Real.log ((Nf n T : ℝ) + 1) := Real.log_nonneg (by linarith [(Nat.cast_nonneg (Nf n T) : (0:ℝ) ≤ _)])
  have hx16 : x ≤ 16 * kT T ^ 2 := by
    rw [hx, hR] at *
    rw [hR] at hlogR
    nlinarith
  have hx0 : 0 ≤ x := by
    rw [hx]; have h1 : 0 ≤ Real.log (2 * (Rf T : ℝ)) := Real.log_nonneg (by rw [hR]; linarith)
    have h2 : (0 : ℝ) ≤ Rf T + 4 := by rw [hR]; linarith
    exact add_nonneg (mul_nonneg h2 hlog0) h1
  have hM1 : (1 : ℝ) ≤ 4 * Kf n T * Df n T * (kT T + 1) := by
    have h1 : (8 : ℝ) ≤ Kf n T := by
      have := Kf_ge n T; unfold Rf at this; exact_mod_cast (by omega : 8 ≤ Kf n T)
    have h3 : (2 : ℝ) ≤ Df n T := by exact_mod_cast Df_ge hn hnT
    have h4 : (16 : ℝ) ≤ Kf n T * Df n T := by nlinarith
    nlinarith
  set M : ℝ := 4 * Kf n T * Df n T * (kT T + 1) with hMdef
  have hMpos : 0 < M := by linarith
  have hqM : qf n T = 1 / M := by rw [eq_div_iff hMpos.ne']; exact hq
  have hceil : (kkf n T : ℝ) ≤ x / qf n T + 1 := by
    unfold kkf; exact (Nat.ceil_lt_add_one (div_nonneg hx0 hq0.le)).le
  rw [hqM, div_div_eq_mul_div, div_one] at hceil
  have hk7 : (kT T : ℝ) ^ 2 * kT T ^ 5 = kT T ^ 7 := by ring
  have h1 : (1 : ℝ) ≤ kT T ^ 7 := one_le_pow₀ (by linarith)
  calc (kkf n T : ℝ) ≤ x * M + 1 := hceil
    _ ≤ 16 * kT T ^ 2 * (640 * kT T ^ 5) + 1 := by gcongr
    _ ≤ 10241 * kT T ^ 7 := by nlinarith

theorem M0_le (h2 : 2 ≤ T) (hn : 1 ≤ n) (hnT : n ≤ T) : M0f n T ≤ 83000 * (kT T : ℝ) ^ 8 := by
  have hk : (2 : ℝ) ≤ kT T := by exact_mod_cast kT_ge h2
  have hkk := kk_le h2 hn hnT
  have hlogN := log_N_le hnT
  have hR : (Rf T : ℝ) ≤ 2 * kT T := by unfold Rf; push_cast; linarith
  have hR0 : (0 : ℝ) ≤ Rf T := Nat.cast_nonneg _
  have hlog0 : 0 ≤ Real.log ((Nf n T : ℝ) + 1) := Real.log_nonneg (by linarith [(Nat.cast_nonneg (Nf n T) : (0:ℝ) ≤ _)])
  have hkk0 : (0 : ℝ) ≤ kkf n T := Nat.cast_nonneg _
  unfold M0f
  have e1 : (Rf T : ℝ) * kkf n T ≤ 2 * kT T * (10241 * kT T ^ 7) := by gcongr
  have e2 : (Rf T : ℝ) * Real.log (Nf n T + 1) ≤ 2 * kT T * (3 * kT T) := by gcongr
  have p1 : (kT T : ℝ) ≤ kT T ^ 8 := le_self_pow₀ (by linarith) (by norm_num)
  have p2 : (kT T : ℝ) ^ 2 ≤ kT T ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
  nlinarith

theorem S_le (h2 : 2 ≤ T) (hn : 1 ≤ n) (hnT : n ≤ T) : (Sf n T : ℝ) ≤ 84000 * (kT T : ℝ) ^ 8 := by
  have hk : (2 : ℝ) ≤ kT T := by exact_mod_cast kT_ge h2
  have hM := M0_le h2 hn hnT
  have hs := s0_le (n := n) h2
  have hM0 : 0 ≤ M0f n T := by
    unfold M0f
    have hlog0 : 0 ≤ Real.log ((Nf n T : ℝ) + 1) := Real.log_nonneg (by linarith [(Nat.cast_nonneg (Nf n T) : (0:ℝ) ≤ _)])
    positivity
  unfold Sf; push_cast
  have := Nat.ceil_lt_add_one hM0
  have p1 : (kT T : ℝ) ≤ kT T ^ 8 := le_self_pow₀ (by linarith) (by norm_num)
  have p0 : (1 : ℝ) ≤ kT T ^ 8 := one_le_pow₀ (by linarith)
  nlinarith

theorem Ns_le (h2 : 2 ≤ T) (hn : 1 ≤ n) (hnT : n ≤ T) : (Nsf n T : ℝ) ≤ 1350000 * (kT T : ℝ) ^ 12 := by
  have hk : (2 : ℝ) ≤ kT T := by exact_mod_cast kT_ge h2
  have hS := S_le h2 hn hnT
  have hs := s0_le (n := n) h2
  have hD : (Df n T : ℝ) ≤ 2 * kT T := by
    have := Df_le n T; have : (Df n T : ℝ) ≤ kT T + 1 := by exact_mod_cast this
    linarith
  have hLv : (Lvf T : ℝ) ≤ 2 * kT T := by unfold Lvf; push_cast; linarith
  have hD0 : (0 : ℝ) ≤ Df n T := Nat.cast_nonneg _
  have hL0 : (0 : ℝ) ≤ Lvf T := Nat.cast_nonneg _
  have hs0 : (0 : ℝ) ≤ s0f n T := Nat.cast_nonneg _
  have hS0 : (0 : ℝ) ≤ Sf n T := Nat.cast_nonneg _
  unfold Nsf; push_cast
  have hDL : (Df n T : ℝ) * Lvf T ≤ 4 * kT T ^ 2 := by nlinarith
  have hDL0 : (0 : ℝ) ≤ Df n T * Lvf T := by positivity
  have hin : (s0f n T : ℝ) + Df n T * Lvf T * Sf n T ≤ 4 * kT T + 4 * kT T ^ 2 * (84000 * kT T ^ 8) := by
    have : (Df n T : ℝ) * Lvf T * Sf n T ≤ 4 * kT T ^ 2 * (84000 * kT T ^ 8) := by gcongr
    linarith
  have h1 : (Df n T : ℝ) * Lvf T * (s0f n T + Df n T * Lvf T * Sf n T) ≤
      4 * kT T ^ 2 * (4 * kT T + 4 * kT T ^ 2 * (84000 * kT T ^ 8)) := by
    apply mul_le_mul hDL hin (by positivity) (by positivity)
  have h2' : (Df n T : ℝ) * s0f n T ≤ 2 * kT T * (4 * kT T) := by gcongr
  have p3 : (kT T : ℝ) ^ 3 ≤ kT T ^ 12 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have p2 : (kT T : ℝ) ^ 2 ≤ kT T ^ 12 := pow_le_pow_right₀ (by linarith) (by norm_num)
  nlinarith

end Bounds3

section BndBound

variable {n T : ℕ} [NeZero n]

theorem delta_small (h2 : 2 ≤ T) (hn : 1 ≤ n) (hnT : n ≤ T) :
    Pool.P0042.delta (Fintype.card (Cpy n T)) (qf n T) (Rf T) (kkf n T) (M0f n T) ≤
      2 / ((Nf n T : ℝ) + 1) ^ 3 := by
  have hcard : Fintype.card (Cpy n T) = Nf n T := Fintype.card_fin _
  rw [hcard]
  have hR1 : 1 ≤ Rf T := by unfold Rf; omega
  have hq0 := qf_pos hn hnT
  have hlog0 : 0 ≤ Real.log ((Nf n T : ℝ) + 1) := Real.log_nonneg (by linarith [(Nat.cast_nonneg (Nf n T) : (0:ℝ) ≤ _)])
  have h := Pool.P0079.delta_le (N := Nf n T) (L := Rf T) (k := kkf n T) (p := qf n T) (M0 := M0f n T) (c := 3)
    hR1 hq0.le (qf_lt_one hn hnT).le
    (by
      have hceil := Nat.le_ceil (((Rf T + 4) * Real.log (Nf n T + 1) + Real.log (2 * Rf T)) / qf n T)
      unfold kkf
      have := mul_le_mul_of_nonneg_left hceil hq0.le
      rw [mul_div_cancel₀ _ hq0.ne'] at this
      push_cast
      linarith)
    (by
      unfold M0f
      have hkk : (0 : ℝ) ≤ kkf n T := Nat.cast_nonneg _
      have hR : (0 : ℝ) ≤ Rf T := Nat.cast_nonneg _
      nlinarith)
  refine h.trans (le_of_eq ?_)
  have hpos : (0 : ℝ) < (Nf n T : ℝ) + 1 := by positivity
  rw [show -(3 * Real.log ((Nf n T : ℝ) + 1)) = Real.log (((Nf n T : ℝ) + 1) ^ 3)⁻¹ by
    rw [Real.log_inv, Real.log_pow]; push_cast; ring, Real.exp_log (by positivity)]
  ring

theorem exp_s0_small (n T : ℕ) :
    Real.exp (Real.exp 1 - 2 - s0f n T) ≤ 1 / ((NEf T : ℝ) * Df n T + 1) ^ 2 := by
  have h := s0_ge n T
  have he : Real.exp 1 < 3 := by have := Real.exp_one_lt_d9; linarith
  have hpos : (0 : ℝ) < (NEf T : ℝ) * Df n T + 1 := by positivity
  calc Real.exp (Real.exp 1 - 2 - s0f n T) ≤ Real.exp (-(2 * Real.log ((NEf T : ℝ) * Df n T + 1))) :=
        Real.exp_le_exp.2 (by linarith)
    _ = 1 / ((NEf T : ℝ) * Df n T + 1) ^ 2 := by
        rw [show -(2 * Real.log ((NEf T : ℝ) * Df n T + 1)) = Real.log (((NEf T : ℝ) * Df n T + 1) ^ 2)⁻¹ by
          rw [Real.log_inv, Real.log_pow]; push_cast; ring, Real.exp_log (by positivity)]
        ring

/-- The failure part: `D·NE·Pb ≤ 1 + 160 k⁴`. -/
theorem fail_le (h2 : 2 ≤ T) (hn : 1 ≤ n) (hnT : n ≤ T) :
    (Df n T : ℝ) * NEf T * (NEf T * Df n T * Real.exp (Real.exp 1 - 2 - s0f n T) +
      NEf T * Df n T * (kT T + 1) * Kf n T *
        Pool.P0042.delta (Fintype.card (Cpy n T)) (qf n T) (Rf T) (kkf n T) (M0f n T)) ≤
      1 + 160 * (kT T : ℝ) ^ 4 := by
  have hk : (2 : ℝ) ≤ kT T := by exact_mod_cast kT_ge h2
  set a : ℝ := (NEf T : ℝ) * Df n T with ha
  have ha1 : (1 : ℝ) ≤ a := by
    have : 1 ≤ NEf T * Df n T := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (NE_pos T).ne' (by have := Df_ge hn hnT; omega))
    rw [ha]; exact_mod_cast this
  have hN : a ≤ (Nf n T : ℝ) + 1 := by
    rw [ha]; unfold Nf; push_cast
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have : (0 : ℝ) ≤ (NEf T : ℝ) * Df n T := by positivity
    nlinarith
  have hd := delta_small h2 hn hnT
  have he := exp_s0_small n T
  have hK := K_le (n := n) h2
  have hK0 : (0 : ℝ) ≤ Kf n T := Nat.cast_nonneg _
  have hdel0 : 0 ≤ Pool.P0042.delta (Fintype.card (Cpy n T)) (qf n T) (Rf T) (kkf n T) (M0f n T) :=
    Pool.P0042.delta_nonneg (qf_lt_one hn hnT).le
  -- first part: a·a·e ≤ 1
  have hpart1 : (Df n T : ℝ) * NEf T * (NEf T * Df n T * Real.exp (Real.exp 1 - 2 - s0f n T)) ≤ 1 := by
    have e1 : (Df n T : ℝ) * NEf T * (NEf T * Df n T * Real.exp (Real.exp 1 - 2 - s0f n T)) =
        a * a * Real.exp (Real.exp 1 - 2 - s0f n T) := by rw [ha]; ring
    rw [e1]
    calc a * a * Real.exp (Real.exp 1 - 2 - s0f n T) ≤ a * a * (1 / (a + 1) ^ 2) := by
          gcongr
      _ ≤ 1 := by
          rw [mul_one_div, div_le_one (by positivity)]; nlinarith
  -- second part: a·a·(k+1)·K·2/(N+1)^3 ≤ 2(k+1)K
  have hpart2 : (Df n T : ℝ) * NEf T * (NEf T * Df n T * (kT T + 1) * Kf n T *
      Pool.P0042.delta (Fintype.card (Cpy n T)) (qf n T) (Rf T) (kkf n T) (M0f n T)) ≤ 160 * kT T ^ 4 := by
    have e1 : (Df n T : ℝ) * NEf T * (NEf T * Df n T * (kT T + 1) * Kf n T *
        Pool.P0042.delta (Fintype.card (Cpy n T)) (qf n T) (Rf T) (kkf n T) (M0f n T)) =
        a * a * ((kT T + 1) * Kf n T) * Pool.P0042.delta (Fintype.card (Cpy n T)) (qf n T) (Rf T) (kkf n T) (M0f n T) := by
      rw [ha]; ring
    rw [e1]
    have hNpos : (0 : ℝ) < (Nf n T : ℝ) + 1 := by positivity
    have haa : a * a * (2 / ((Nf n T : ℝ) + 1) ^ 3) ≤ 2 := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      have : a * a ≤ ((Nf n T : ℝ) + 1) ^ 3 := by
        have h1 : a * a ≤ ((Nf n T : ℝ) + 1) * ((Nf n T : ℝ) + 1) := by gcongr
        have h2 : (1 : ℝ) ≤ (Nf n T : ℝ) + 1 := by linarith
        nlinarith
      linarith
    have hkK : ((kT T : ℝ) + 1) * Kf n T ≤ 80 * kT T ^ 4 := by nlinarith
    calc a * a * (((kT T : ℝ) + 1) * Kf n T) * Pool.P0042.delta (Fintype.card (Cpy n T)) (qf n T) (Rf T)
          (kkf n T) (M0f n T)
        ≤ a * a * (((kT T : ℝ) + 1) * Kf n T) * (2 / ((Nf n T : ℝ) + 1) ^ 3) := by gcongr
      _ = (a * a * (2 / ((Nf n T : ℝ) + 1) ^ 3)) * (((kT T : ℝ) + 1) * Kf n T) := by ring
      _ ≤ 2 * (80 * kT T ^ 4) := by gcongr
      _ = 160 * kT T ^ 4 := by ring
  rw [mul_add]; linarith

end BndBound

section BndMain

variable {n T : ℕ} [NeZero n]

theorem DLv_le (h2 : 2 ≤ T) (hn : 1 ≤ n) (hnT : n ≤ T) :
    (Df n T * Lvf T * (s0f n T + Df n T * Lvf T * Sf n T + 1) : ℝ) ≤ 1344024 * (kT T : ℝ) ^ 12 := by
  have hk : (2 : ℝ) ≤ kT T := by exact_mod_cast kT_ge h2
  have hS := S_le h2 hn hnT
  have hs := s0_le (n := n) h2
  have hD : (Df n T : ℝ) ≤ 2 * kT T := by
    have := Df_le n T; have : (Df n T : ℝ) ≤ kT T + 1 := by exact_mod_cast this
    linarith
  have hLv : (Lvf T : ℝ) ≤ 2 * kT T := by unfold Lvf; push_cast; linarith
  have hD0 : (0 : ℝ) ≤ Df n T := Nat.cast_nonneg _
  have hL0 : (0 : ℝ) ≤ Lvf T := Nat.cast_nonneg _
  have hS0 : (0 : ℝ) ≤ Sf n T := Nat.cast_nonneg _
  have hDL : (Df n T : ℝ) * Lvf T ≤ 4 * kT T ^ 2 := by nlinarith
  have hin : (s0f n T : ℝ) + Df n T * Lvf T * Sf n T + 1 ≤ 4 * kT T + 4 * kT T ^ 2 * (84000 * kT T ^ 8) + 1 := by
    have : (Df n T : ℝ) * Lvf T * Sf n T ≤ 4 * kT T ^ 2 * (84000 * kT T ^ 8) := by gcongr
    linarith
  have h1 : (Df n T : ℝ) * Lvf T * (s0f n T + Df n T * Lvf T * Sf n T + 1) ≤
      4 * kT T ^ 2 * (4 * kT T + 4 * kT T ^ 2 * (84000 * kT T ^ 8) + 1) :=
    mul_le_mul hDL hin (by positivity) (by positivity)
  have p3 : (kT T : ℝ) ^ 3 ≤ kT T ^ 12 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have p2 : (kT T : ℝ) ^ 2 ≤ kT T ^ 12 := pow_le_pow_right₀ (by linarith) (by norm_num)
  push_cast
  nlinarith

set_option maxHeartbeats 1000000 in
/-- **The explicit bound is `O(k¹⁵ √(n·NE))`.** -/
theorem Bnd_le (h2 : 2 ≤ T) (hn : 1 ≤ n) (hnT : n ≤ T) :
    Bnd n T ≤ 2 * 10 ^ 8 * (kT T : ℝ) ^ 15 * Real.sqrt (n * NEf T) := by
  unfold Bnd
  have hk : (2 : ℝ) ≤ kT T := by exact_mod_cast kT_ge h2
  have hk1 : (1 : ℝ) ≤ kT T := by linarith
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hNE : (n : ℝ) ≤ NEf T := by exact_mod_cast (n_lt_NE hnT).le
  have hNEpos : (0 : ℝ) < NEf T := by linarith
  set s := Real.sqrt (n * NEf T) with hsdef
  set η := ηf n T with hηdef
  have hηpos : 0 < η := by rw [hηdef]; unfold ηf; positivity
  have hss : s * s = n * NEf T := Real.mul_self_sqrt (by positivity)
  have hηη : η * η = n / NEf T := Real.mul_self_sqrt (by positivity)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hns : (n : ℝ) ≤ s := by
    rw [hsdef]; apply Real.le_sqrt_of_sq_le; nlinarith
  have hs1 : (1 : ℝ) ≤ s := hnR.trans hns
  have hηs : η * s = n := by
    have : (η * s) * (η * s) = n * n := by
      calc (η * s) * (η * s) = (η * η) * (s * s) := by ring
        _ = n / NEf T * (n * NEf T) := by rw [hηη, hss]
        _ = n * n := by field_simp
    have h0 : 0 ≤ η * s := by positivity
    nlinarith
  have hnη : (n : ℝ) / η = s := by rw [div_eq_iff hηpos.ne']; linarith
  have hinvη : 1 / η ≤ s := by
    rw [div_le_iff₀ hηpos]; nlinarith
  have hηNE : η * NEf T = s := by
    have : η * NEf T * η = s * η := by
      calc η * NEf T * η = (η * η) * NEf T := by ring
        _ = n := by rw [hηη]; field_simp
        _ = s * η := by linarith
    exact mul_right_cancel₀ hηpos.ne' this
  -- α
  have hspec := log_spec_le hn hnT
  have hδNE : 2 * (δf T / 2) * NEf T = 1 := by unfold δf; field_simp
  have hR : (Rf T : ℝ) ≤ 2 * kT T := by unfold Rf; push_cast; linarith
  have hR0 : (0 : ℝ) ≤ Rf T := Nat.cast_nonneg _
  have hlogS0 : 0 ≤ Real.log (Fintype.card (Pool.P0089.Spec (Cpy n T) (kT T))) := by
    apply Real.log_nonneg; rw [card_spec]; push_cast
    have := Nf_pos hn hnT
    have : (1 : ℝ) ≤ Nf n T := by exact_mod_cast this
    have : (1 : ℝ) ≤ (kT T + 1) * 2 ^ kT T := by
      have : (1 : ℝ) ≤ 2 ^ kT T := one_le_pow₀ (by norm_num)
      nlinarith
    nlinarith
  set αn := (2 * (kT T : ℝ) + 1) * (Real.log (Fintype.card (Pool.P0089.Spec (Cpy n T) (kT T))) +
    2 * (δf T / 2) * NEf T) with hαn
  have hαn_le : αn ≤ 15 * kT T ^ 2 := by
    rw [hαn, hδNE]
    have h1 : (0 : ℝ) ≤ 2 * kT T + 1 := by positivity
    have := mul_le_mul_of_nonneg_left hspec h1
    nlinarith
  have hαn0 : 0 ≤ αn := by rw [hαn, hδNE]; positivity
  have hRα : (Rf T : ℝ) * (αn / η) ≤ 30 * kT T ^ 3 * (1 / η) := by
    have : (Rf T : ℝ) * αn ≤ 2 * kT T * (15 * kT T ^ 2) := by gcongr
    calc (Rf T : ℝ) * (αn / η) = (Rf T * αn) * (1 / η) := by ring
      _ ≤ (2 * kT T * (15 * kT T ^ 2)) * (1 / η) := by gcongr
      _ = 30 * kT T ^ 3 * (1 / η) := by ring
  -- the pieces
  have hNEB := NE_div_Bt0 hn hnT
  have hNEB0 : (0 : ℝ) ≤ NEf T / Btf n T 0 := by positivity
  have hRα0 : 0 ≤ (Rf T : ℝ) * (αn / η) := by positivity
  have hT1 : (1 + (Rf T : ℝ) * (αn / η)) * (NEf T / Btf n T 0) ≤ n + 30 * kT T ^ 3 * s := by
    calc (1 + (Rf T : ℝ) * (αn / η)) * (NEf T / Btf n T 0) ≤ (1 + 30 * kT T ^ 3 * (1 / η)) * n := by
          gcongr
      _ = n + 30 * kT T ^ 3 * (n / η) := by ring
      _ = n + 30 * kT T ^ 3 * s := by rw [hnη]
  have hT2 : η / 2 * NEf T = s / 2 := by rw [div_mul_eq_mul_div, hηNE]
  -- X
  have hopp := opp_half hn hnT
  set Q := (1 / (n : ℝ)) * (1 - qf n T) ^ (Kf n T * (Df n T * (2 * kT T + NEf T / 2 ^ kT T + 1))) with hQ
  have hQ : 1 / (2 * (n : ℝ)) ≤ Q := by
    rw [hQ]; rw [show 1 / (2 * (n : ℝ)) = (1 / n) * (1 / 2) by field_simp]
    exact mul_le_mul_of_nonneg_left hopp (by positivity)
  have hQpos : 0 < Q := lt_of_lt_of_le (by positivity) hQ
  have hDLv := DLv_le h2 hn hnT
  have hDLv0 : (0 : ℝ) ≤ (Df n T * Lvf T * (s0f n T + Df n T * Lvf T * Sf n T + 1) : ℝ) := by positivity
  have hX : (Df n T * Lvf T * (s0f n T + Df n T * Lvf T * Sf n T + 1) : ℝ) / Q ≤
      2 * n * (1344024 * kT T ^ 12) := by
    rw [div_le_iff₀ hQpos]
    have h1 : (1344024 * kT T ^ 12 : ℝ) = 2 * n * (1344024 * kT T ^ 12) * (1 / (2 * n)) := by field_simp
    calc (Df n T * Lvf T * (s0f n T + Df n T * Lvf T * Sf n T + 1) : ℝ) ≤ 1344024 * kT T ^ 12 := hDLv
      _ = 2 * n * (1344024 * kT T ^ 12) * (1 / (2 * n)) := h1
      _ ≤ 2 * n * (1344024 * kT T ^ 12) * Q := by gcongr
  have hfail := fail_le h2 hn hnT
  set Pb := (NEf T : ℝ) * Df n T * Real.exp (Real.exp 1 - 2 - s0f n T) + NEf T * Df n T * (kT T + 1) * Kf n T *
    Pool.P0042.delta (Fintype.card (Cpy n T)) (qf n T) (Rf T) (kkf n T) (M0f n T) with hPb
  have hPb0 : 0 ≤ Pb := by
    rw [hPb]
    have := Pool.P0042.delta_nonneg (N := Fintype.card (Cpy n T)) (L := Rf T) (k := kkf n T) (M0 := M0f n T)
      (qf_lt_one hn hnT).le
    positivity
  have hZ : (NEf T : ℝ) * Pb ≤ 1 + 160 * kT T ^ 4 := by
    have hD1 : (1 : ℝ) ≤ Df n T := by exact_mod_cast (show 1 ≤ Df n T by have := Df_ge hn hnT; omega)
    calc (NEf T : ℝ) * Pb = 1 * (NEf T * Pb) := by ring
      _ ≤ Df n T * (NEf T * Pb) := mul_le_mul_of_nonneg_right hD1 (by positivity)
      _ = Df n T * NEf T * Pb := by ring
      _ ≤ 1 + 160 * kT T ^ 4 := hfail
  -- powers
  have p4 : (kT T : ℝ) ^ 4 ≤ kT T ^ 15 := pow_le_pow_right₀ hk1 (by norm_num)
  have p3 : (kT T : ℝ) ^ 3 ≤ kT T ^ 15 := pow_le_pow_right₀ hk1 (by norm_num)
  have p7 : (kT T : ℝ) ^ 7 ≤ kT T ^ 15 := pow_le_pow_right₀ hk1 (by norm_num)
  have p12 : (kT T : ℝ) ^ 12 ≤ kT T ^ 15 := pow_le_pow_right₀ hk1 (by norm_num)
  have p0 : (1 : ℝ) ≤ kT T ^ 15 := one_le_pow₀ hk1
  -- the A2 · (X + Y) term
  have hA2 : (1 + (Rf T : ℝ) * (αn / η)) * 2 + 1 ≤ 3 + 60 * kT T ^ 3 * (1 / η) := by linarith
  have hXY : (Df n T * Lvf T * (s0f n T + Df n T * Lvf T * Sf n T + 1) : ℝ) / Q + Df n T * NEf T * Pb ≤
      2 * n * (1344024 * kT T ^ 12) + (1 + 160 * kT T ^ 4) := add_le_add hX hfail
  have hXY0 : 0 ≤ (Df n T * Lvf T * (s0f n T + Df n T * Lvf T * Sf n T + 1) : ℝ) / Q + Df n T * NEf T * Pb := by
    positivity
  have hT3 : ((1 + (Rf T : ℝ) * (αn / η)) * 2 + 1) *
      ((Df n T * Lvf T * (s0f n T + Df n T * Lvf T * Sf n T + 1) : ℝ) / Q + Df n T * NEf T * Pb) ≤
      (3 + 60 * kT T ^ 3 * (1 / η)) * (2 * n * (1344024 * kT T ^ 12) + (1 + 160 * kT T ^ 4)) :=
    mul_le_mul hA2 hXY hXY0 (by positivity)
  have hexp : (3 + 60 * kT T ^ 3 * (1 / η)) * (2 * n * (1344024 * kT T ^ 12) + (1 + 160 * kT T ^ 4)) =
      8064144 * kT T ^ 12 * n + 3 * (1 + 160 * kT T ^ 4) + 161282880 * kT T ^ 15 * (n / η) +
        60 * kT T ^ 3 * (1 + 160 * kT T ^ 4) * (1 / η) := by ring
  have hlast : 60 * (kT T : ℝ) ^ 3 * (1 + 160 * kT T ^ 4) * (1 / η) ≤ 9660 * kT T ^ 7 * s := by
    have : 60 * (kT T : ℝ) ^ 3 * (1 + 160 * kT T ^ 4) ≤ 9660 * kT T ^ 7 := by
      have : (kT T : ℝ) ^ 3 ≤ kT T ^ 7 := pow_le_pow_right₀ hk1 (by norm_num)
      nlinarith
    calc 60 * (kT T : ℝ) ^ 3 * (1 + 160 * kT T ^ 4) * (1 / η) ≤ 9660 * kT T ^ 7 * (1 / η) := by gcongr
      _ ≤ 9660 * kT T ^ 7 * s := by gcongr
  rw [hnη] at hexp
  have hK15s : 0 ≤ (kT T : ℝ) ^ 15 * s := by positivity
  have f2 : (kT T : ℝ) ^ 3 * s ≤ kT T ^ 15 * s := mul_le_mul_of_nonneg_right p3 hs0
  have f3 : s ≤ (kT T : ℝ) ^ 15 * s := by
    calc s = 1 * s := by ring
      _ ≤ (kT T : ℝ) ^ 15 * s := mul_le_mul_of_nonneg_right p0 hs0
  have f1 : (n : ℝ) ≤ kT T ^ 15 * s := hns.trans f3
  have f4 : (kT T : ℝ) ^ 12 * n ≤ kT T ^ 15 * s := by
    have : (kT T : ℝ) ^ 12 * n ≤ kT T ^ 12 * s := mul_le_mul_of_nonneg_left hns (by positivity)
    have : (kT T : ℝ) ^ 12 * s ≤ kT T ^ 15 * s := mul_le_mul_of_nonneg_right p12 hs0
    linarith
  have f5 : (1 : ℝ) ≤ kT T ^ 15 * s := hs1.trans f3
  have f6 : (kT T : ℝ) ^ 4 ≤ kT T ^ 15 * s := by
    have : (kT T : ℝ) ^ 15 ≤ kT T ^ 15 * s := le_mul_of_one_le_right (by positivity) hs1
    linarith only [this, p4]
  have f7 : (kT T : ℝ) ^ 7 * s ≤ kT T ^ 15 * s := mul_le_mul_of_nonneg_right p7 hs0
  linarith only [hT1, hT2, hT3, hexp, hlast, hZ, f1, f2, f3, f4, f5, f6, f7]

end BndMain

end Pool.P0123
