import Pool.P0147.Params

/-!
# The concrete machine: regret `≤ 10^30·√(nT)·log(nT)^27`, memory `≤ 10^27·log(nT)^26` bits

`regret_final` is `Par.regret_F_le` with `Par.FboundF_poly` and P0121's `Λ_le_log` (`Λ ≤ 3·log(nT)`).
`memBits_final` is P0128's `memBits_fom_le` with `memArg_le` (the state-count argument is `≤ 2^{8Λ²}`),
`log₂(NE+1) ≤ Λ`, `log₂ Ns ≤ Ns` and `NsF ≤ 10^7·Λ^12`. The clock is not counted (P0027 adds it).
-/

namespace Pool.P0147.Final

open Finset Pool.P0104 Pool.P0121.TPar Pool.P0121.TM Pool.P0128 Pool.P0147.Par

variable {n T : ℕ} [NeZero n]

section Final

variable (hn : 2 ≤ n) (hnT : n ≤ T)
include hn hnT

open Classical in
/-- **The concrete one-free-observation machine's regret**: `≤ 10^30·√(nT)·log(nT)^27` for `2 ≤ n ≤ T`. -/
theorem regret_final (ℓ : Pool.P0001.LossSeq n) :
    (fom (pF n T (ηF n T)) (ps_mem n) (qp_mem n T)).toQ.regret ℓ T ≤
      10 ^ 30 * Real.sqrt (n * T) * Real.log (n * T) ^ 27 := by
  have h1 := regret_F_le hn hnT (ηF_pos hn hnT) ηF_le_one ℓ
  have h2 := FboundF_poly hn hnT
  have hΛ : (3 : ℝ) ≤ Λn n T := by exact_mod_cast Λn_ge hn hnT
  have h3 : (Λn n T : ℝ) ^ 27 ≤ (3 * Real.log (n * T)) ^ 27 :=
    pow_le_pow_left₀ (by linarith) (Λ_le_log hn hnT) 27
  have h4 : (4 : ℝ) ≤ n * T := by exact_mod_cast nT_ge hn hnT
  have hl : 0 ≤ Real.log ((n : ℝ) * T) := Real.log_nonneg (by linarith)
  have hs0 : 0 ≤ Real.sqrt ((n : ℝ) * T) := Real.sqrt_nonneg _
  calc (fom (pF n T (ηF n T)) (ps_mem n) (qp_mem n T)).toQ.regret ℓ T
      ≤ 30000000000000000 * Real.sqrt (n * T) * (Λn n T : ℝ) ^ 27 := h1.trans h2
    _ ≤ 30000000000000000 * Real.sqrt (n * T) * (3 * Real.log (n * T)) ^ 27 := by gcongr
    _ = (30000000000000000 * 3 ^ 27) * (Real.sqrt (n * T) * Real.log (n * T) ^ 27) := by ring
    _ ≤ 10 ^ 30 * (Real.sqrt (n * T) * Real.log (n * T) ^ 27) :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = _ := by ring

/-- The state-count argument of P0104's memory bound is at most `2^{8Λ²}`. -/
theorem memArg_le (η : ℝ) :
    Fintype.card (Cp n (NEp n T) (Dp n T)) * 2 ^ ((pF n T η).Lt + 1) * (pF n T η).HB + 1 ≤ 2 ^ (8 * Λn n T ^ 2) := by
  set Λ := Λn n T with hΛdef
  have hΛ3 : 3 ≤ Λ := Λn_ge hn hnT
  have ha := N1_le hn hnT
  have hb := NE1_le hn hnT
  have hc : Fintype.card (Cp n (NEp n T) (Dp n T)) = NEp n T * Dp n T * n := Fintype.card_fin _
  have hD := Dp_le hn hnT
  have hD1 := Dp_pos (n := n) (T := T)
  have hL := Lp_le hn hnT
  have hg : 2 ^ ((pF n T η).Lt + 1) ≤ 2 ^ (Λ * (Λ + 2)) := by
    apply Nat.pow_le_pow_right (by norm_num)
    show Dp n T * Lvp n T - 1 + 1 ≤ Λ * (Λ + 2)
    have h2 : Lvp n T ≤ Λ + 2 := by unfold Lvp; omega
    have h3 : 1 ≤ Dp n T * Lvp n T := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by unfold Lvp; omega))
    rw [Nat.sub_add_cancel h3]
    exact Nat.mul_le_mul hD h2
  have hM : (NEp n T + 1) * (MMF n T + 1) ≤ 2 ^ (3 * Λ) := by
    have e : MMF n T + 1 ≤ (NEp n T + 1) * (NEp n T + 1) := by unfold MMF; nlinarith
    have e2 : 2 ^ (3 * Λ) = 2 ^ Λ * (2 ^ Λ * 2 ^ Λ) := by ring
    rw [e2]
    exact Nat.mul_le_mul hb (e.trans (Nat.mul_le_mul hb hb))
  have hH : (pF n T η).HB ≤ 2 ^ (3 * Λ * (Λ + 1)) := by
    show ((NEp n T + 1) * (MMF n T + 1)) ^ (Lp n T + 1) ≤ _
    calc ((NEp n T + 1) * (MMF n T + 1)) ^ (Lp n T + 1) ≤ (2 ^ (3 * Λ)) ^ (Lp n T + 1) := Nat.pow_le_pow_left hM _
      _ ≤ (2 ^ (3 * Λ)) ^ (Λ + 1) := Nat.pow_le_pow_right (Nat.two_pow_pos _) (by omega)
      _ = 2 ^ (3 * Λ * (Λ + 1)) := by rw [← pow_mul]
  have hX1 : 1 ≤ 2 ^ ((pF n T η).Lt + 1) * (pF n T η).HB :=
    Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by positivity) (Prm.HB_pos _).ne')
  rw [hc]
  have h1 : NEp n T * Dp n T * n * 2 ^ ((pF n T η).Lt + 1) * (pF n T η).HB + 1 ≤
      (NEp n T * Dp n T * n + 1) * (2 ^ ((pF n T η).Lt + 1) * (pF n T η).HB) := by
    rw [add_mul, one_mul, mul_assoc (NEp n T * Dp n T * n)]; omega
  refine h1.trans ?_
  have h2 : (NEp n T * Dp n T * n + 1) * (2 ^ ((pF n T η).Lt + 1) * (pF n T η).HB) ≤
      2 ^ (3 * Λ) * (2 ^ (Λ * (Λ + 2)) * 2 ^ (3 * Λ * (Λ + 1))) :=
    Nat.mul_le_mul ha (Nat.mul_le_mul hg hH)
  refine h2.trans ?_
  rw [← pow_add, ← pow_add]
  apply Nat.pow_le_pow_right (by norm_num)
  nlinarith

open Classical in
/-- **Memory of the concrete machine**: `≤ 10^27·log(nT)^26` bits (clock not counted). -/
theorem memBits_final (η : ℝ) :
    (fom (pF n T η) (ps_mem n) (qp_mem n T)).toQ.memBits ≤ 10 ^ 27 * Real.log (n * T) ^ 26 := by
  have h := memBits_fom_le (pF n T η) (ps_mem n) (qp_mem n T)
  have hΛ : (3 : ℝ) ≤ Λn n T := by exact_mod_cast Λn_ge hn hnT
  have hN := NsF_le hn hnT
  have hN0 : (0 : ℝ) ≤ NsF n T := Nat.cast_nonneg _
  have hN1 : (1 : ℝ) ≤ NsF n T := by exact_mod_cast NsF_pos n T
  have hA : Real.logb 2 ((Fintype.card (Cp n (NEp n T) (Dp n T)) * 2 ^ ((pF n T η).Lt + 1) * (pF n T η).HB + 1 : ℕ) : ℝ) ≤
      8 * (Λn n T : ℝ) ^ 2 := by
    have hz := memArg_le hn hnT η
    calc Real.logb 2 ((Fintype.card (Cp n (NEp n T) (Dp n T)) * 2 ^ ((pF n T η).Lt + 1) * (pF n T η).HB + 1 : ℕ) : ℝ)
        ≤ Real.logb 2 ((2 : ℝ) ^ (8 * Λn n T ^ 2)) := by
          apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
          exact_mod_cast hz
      _ = 8 * (Λn n T : ℝ) ^ 2 := by rw [Real.logb_pow]; simp
  have hTT : Real.logb 2 (((pF n T η).TT : ℝ) + 1) ≤ Λn n T := by
    have hb := NE1_le hn hnT
    calc Real.logb 2 (((pF n T η).TT : ℝ) + 1) = Real.logb 2 ((NEp n T + 1 : ℕ) : ℝ) := by
          show Real.logb 2 ((NEp n T : ℝ) + 1) = _; push_cast; rfl
      _ ≤ Real.logb 2 ((2 : ℝ) ^ Λn n T) := by
          apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
          exact_mod_cast hb
      _ = Λn n T := by rw [Real.logb_pow]; simp
  have hNs : Real.logb 2 ((pF n T η).Ns : ℝ) ≤ NsF n T := by
    have hb : NsF n T ≤ 2 ^ NsF n T := (Nat.lt_two_pow_self).le
    calc Real.logb 2 ((pF n T η).Ns : ℝ) = Real.logb 2 (NsF n T : ℝ) := rfl
      _ ≤ Real.logb 2 ((2 : ℝ) ^ NsF n T) := by
          apply Real.logb_le_logb_of_le (by norm_num) (by linarith)
          exact_mod_cast hb
      _ = NsF n T := by rw [Real.logb_pow]; simp
  have hTT0 : 0 ≤ Real.logb 2 (((pF n T η).TT : ℝ) + 1) :=
    Real.logb_nonneg (by norm_num) (by have : (0 : ℝ) ≤ (pF n T η).TT := Nat.cast_nonneg _
                                       linarith)
  have hA0 : 0 ≤ Real.logb 2 ((Fintype.card (Cp n (NEp n T) (Dp n T)) * 2 ^ ((pF n T η).Lt + 1) * (pF n T η).HB + 1 : ℕ) : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast Nat.le_add_left 1 _)
  have hNN : (((pF n T η).Ns * (pF n T η).Ns : ℕ) : ℝ) ≤ 10000000 * (Λn n T : ℝ) ^ 12 * (10000000 * (Λn n T : ℝ) ^ 12) := by
    show ((NsF n T * NsF n T : ℕ) : ℝ) ≤ _
    push_cast
    exact mul_le_mul hN hN hN0 (by positivity)
  have hΛ1 : (1 : ℝ) ≤ Λn n T := by linarith
  have t1 : ((pF n T η).Ns : ℝ) * Real.logb 2 ((Fintype.card (Cp n (NEp n T) (Dp n T)) * 2 ^ ((pF n T η).Lt + 1) *
      (pF n T η).HB + 1 : ℕ) : ℝ) ≤ 10000000 * (Λn n T : ℝ) ^ 12 * (8 * (Λn n T : ℝ) ^ 2) :=
    mul_le_mul hN hA hA0 (by positivity)
  have t2 : (((pF n T η).Ns * (pF n T η).Ns : ℕ) : ℝ) * Real.logb 2 (((pF n T η).TT : ℝ) + 1) ≤
      10000000 * (Λn n T : ℝ) ^ 12 * (10000000 * (Λn n T : ℝ) ^ 12) * Λn n T :=
    mul_le_mul hNN hTT hTT0 (by positivity)
  have p14 := pow_le_pow_right₀ hΛ1 (show 14 ≤ 26 by norm_num)
  have p25 := pow_le_pow_right₀ hΛ1 (show 25 ≤ 26 by norm_num)
  have p12 := pow_le_pow_right₀ hΛ1 (show 12 ≤ 26 by norm_num)
  have e1 : 10000000 * (Λn n T : ℝ) ^ 12 * (8 * (Λn n T : ℝ) ^ 2) = 80000000 * (Λn n T : ℝ) ^ 14 := by ring
  have e2 : 10000000 * (Λn n T : ℝ) ^ 12 * (10000000 * (Λn n T : ℝ) ^ 12) * Λn n T =
      100000000000000 * (Λn n T : ℝ) ^ 25 := by ring
  have hsum : (fom (pF n T η) (ps_mem n) (qp_mem n T)).toQ.memBits ≤ 200000000000000 * (Λn n T : ℝ) ^ 26 := by
    have hh : (fom (pF n T η) (ps_mem n) (qp_mem n T)).toQ.memBits ≤
        ((pF n T η).Ns : ℝ) * Real.logb 2 ((Fintype.card (Cp n (NEp n T) (Dp n T)) * 2 ^ ((pF n T η).Lt + 1) *
          (pF n T η).HB + 1 : ℕ) : ℝ) +
        (((pF n T η).Ns * (pF n T η).Ns : ℕ) : ℝ) * Real.logb 2 (((pF n T η).TT : ℝ) + 1) +
        Real.logb 2 ((pF n T η).Ns : ℝ) := by
      convert h using 4; push_cast; rfl
    linarith
  have h3 : (Λn n T : ℝ) ^ 26 ≤ (3 * Real.log (n * T)) ^ 26 :=
    pow_le_pow_left₀ (by linarith) (Λ_le_log hn hnT) 26
  have h4 : (4 : ℝ) ≤ n * T := by exact_mod_cast nT_ge hn hnT
  have hl : 0 ≤ Real.log ((n : ℝ) * T) := Real.log_nonneg (by linarith)
  calc (fom (pF n T η) (ps_mem n) (qp_mem n T)).toQ.memBits ≤ 200000000000000 * (Λn n T : ℝ) ^ 26 := hsum
    _ ≤ 200000000000000 * (3 * Real.log (n * T)) ^ 26 := by gcongr
    _ = (200000000000000 * 3 ^ 26) * Real.log (n * T) ^ 26 := by ring
    _ ≤ 10 ^ 27 * Real.log (n * T) ^ 26 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

end Final

end Pool.P0147.Final
