import Pool.P0027.Probe
import Pool.P0021.Proof

/-!
# Proof of `probeRate_of_playBlindLearners`

For `2 ≤ n ≤ T`: block length `B = ⌈(T/n)^{1/3}⌉` (`Bp`) and `T' = T / B`.
* If `n ≤ T'`: the machine is `(probeMachine … A).withClock T`, with `A` the hypothesised learner for
  `(n, T')`. Regret ≤ `B · c √(n T') log(n T')^j + T' + (T − T' B)` (`regret_probeMachine_le`,
  `Pool.P0015.regret_le_regret_add`), bounded by `probe_main_bound`.
* Otherwise: P0021's `trivialMachine`. For `n = 1` the regret is `0` (`Pool.P0021.regret_one`). If fewer than
  `n` blocks fit, `T ≤ 3 n^{1/3} T^{2/3}` (`probe_fallback`).
-/

open scoped ENNReal

namespace Pool.P0027

open Pool.P0001 Pool.P0015 Pool.P0021

/-- The block length `⌈(T/n)^{1/3}⌉`. -/
noncomputable def Bp (n T : ℕ) : ℕ := ⌈xr n T⌉₊

lemma Bp_le {n T : ℕ} (hn : 1 ≤ n) (hnT : n ≤ T) : (Bp n T : ℝ) ≤ 2 * xr n T := by
  have hx := one_le_xr hn hnT
  have h1 : (⌈xr n T⌉₊ : ℝ) < xr n T + 1 := Nat.ceil_lt_add_one (by linarith)
  unfold Bp; linarith

lemma Bp_pos {n T : ℕ} (hn : 1 ≤ n) (hnT : n ≤ T) : 0 < Bp n T := by
  have hx := one_le_xr hn hnT
  unfold Bp
  exact Nat.ceil_pos.2 (by linarith)

lemma n_le_P {n T : ℕ} (hn : 1 ≤ n) (hnT : n ≤ T) :
    (n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 3) * (T : ℝ) ^ ((2 : ℝ) / 3) := by
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have hle : (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (T : ℝ) ^ ((2 : ℝ) / 3) :=
    Real.rpow_le_rpow hn0 (by exact_mod_cast hnT) (by norm_num)
  have : (n : ℝ) = (n : ℝ) ^ ((1 : ℝ) / 3) * (n : ℝ) ^ ((2 : ℝ) / 3) := by
    rw [← Real.rpow_add' hn0 (by norm_num)]; norm_num
  calc (n : ℝ) = (n : ℝ) ^ ((1 : ℝ) / 3) * (n : ℝ) ^ ((2 : ℝ) / 3) := this
    _ ≤ _ := mul_le_mul_of_nonneg_left hle (by positivity)

lemma probe_main_bound {n T : ℕ} (hn : 2 ≤ n) (hnT : n ≤ T) (c L : ℝ) (j : ℕ) (hL : 1 ≤ L)
    (lj : ℝ) (hlj0 : 0 ≤ lj) (hlj : lj ≤ L) :
    (Bp n T : ℝ) * (c * Real.sqrt (n * (T / Bp n T : ℕ)) * lj ^ j) + (T / Bp n T : ℕ) +
      ((T - (T / Bp n T) * Bp n T : ℕ) : ℝ) ≤
      (2 * |c| + 3) * ((n : ℝ) ^ ((1 : ℝ) / 3) * (T : ℝ) ^ ((2 : ℝ) / 3)) * L ^ j := by
  set B := Bp n T with hBdef
  set T' := T / B with hT'def
  set x := xr n T with hxdef
  set P := (n : ℝ) ^ ((1 : ℝ) / 3) * (T : ℝ) ^ ((2 : ℝ) / 3) with hPdef
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : (0 : ℝ) < n := by linarith
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast (show 1 ≤ T by omega)
  have hT0 : (0 : ℝ) < T := by linarith
  have hx1 : 1 ≤ x := one_le_xr (by omega) hnT
  have hxB : x ≤ B := Nat.le_ceil _
  have hBle : (B : ℝ) ≤ 2 * x := Bp_le (by omega) hnT
  have hB0 : (0 : ℝ) < B := by linarith
  have hP0 : 0 ≤ P := by positivity
  have hT'B : (T' : ℝ) * B ≤ T := by exact_mod_cast Nat.div_mul_le_self T B
  have hsqx : Real.sqrt (n * T * x) = P := by rw [hxdef, xr]; exact sqrt_nTx hn0 hT0.le
  have h1 : (B : ℝ) * Real.sqrt (n * T') ≤ 2 * P := by
    rw [show (B : ℝ) * Real.sqrt (n * T') = Real.sqrt ((B : ℝ) ^ 2 * (n * T')) by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hB0.le]]
    calc Real.sqrt ((B : ℝ) ^ 2 * (n * T')) ≤ Real.sqrt (4 * (n * T * x)) := by
          apply Real.sqrt_le_sqrt
          have e1 := mul_le_mul_of_nonneg_left hT'B (show (0 : ℝ) ≤ n * B by positivity)
          have e2 := mul_le_mul_of_nonneg_left hBle (show (0 : ℝ) ≤ n * T by positivity)
          have e3 : (B : ℝ) ^ 2 * (n * T') = (n * B) * (T' * B) := by ring
          have e4 : (0 : ℝ) ≤ n * T * x := by positivity
          rw [e3]
          linarith
      _ = 2 * P := by
          rw [Real.sqrt_mul (by norm_num), hsqx, show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
  have h3 : (T' : ℝ) ≤ P := by
    calc (T' : ℝ) ≤ T / B := Nat.cast_div_le
      _ ≤ T / x := div_le_div_of_nonneg_left hT0.le (by linarith) hxB
      _ = P := by rw [hxdef, xr]; exact T_div_x hn0 hT0
  have hx2 : x ≤ P := by
    have hx3 : x ^ 3 * n = T := by rw [hxdef, xr, cube_rpow (by positivity)]; field_simp
    have hxx : x * x ≤ x ^ 3 := by nlinarith
    have hx3n : x ^ 3 ≤ x ^ 3 * n := le_mul_of_one_le_right (by positivity) hn1
    have : x * x ≤ T := by linarith
    calc x ≤ T / x := by rw [le_div_iff₀ (by linarith)]; linarith
      _ = P := by rw [hxdef, xr]; exact T_div_x hn0 hT0
  have h4 : ((T - T' * B : ℕ) : ℝ) ≤ 2 * P := by
    have hlt : T - T' * B < B := by
      have hB0' : 0 < B := Bp_pos (by omega) hnT
      have h0 := Nat.lt_div_mul_add (a := T) hB0'
      have h' : T / B * B = T' * B := rfl
      omega
    have : ((T - T' * B : ℕ) : ℝ) ≤ B := by exact_mod_cast hlt.le
    linarith
  have hL1 : 1 ≤ L ^ j := one_le_pow₀ hL
  have hljL : lj ^ j ≤ L ^ j := pow_le_pow_left₀ hlj0 hlj j
  have hA : (B : ℝ) * (c * Real.sqrt (n * T') * lj ^ j) ≤ |c| * (2 * P) * L ^ j := by
    calc (B : ℝ) * (c * Real.sqrt (n * T') * lj ^ j)
        ≤ (B : ℝ) * (|c| * Real.sqrt (n * T') * L ^ j) := by
          gcongr
          exact le_abs_self c
      _ = |c| * ((B : ℝ) * Real.sqrt (n * T')) * L ^ j := by ring
      _ ≤ |c| * (2 * P) * L ^ j := by gcongr
  have hrest : (T' : ℝ) + ((T - T' * B : ℕ) : ℝ) ≤ 3 * P * L ^ j := by
    have : 3 * P ≤ 3 * P * L ^ j := le_mul_of_one_le_right (by positivity) hL1
    linarith
  have e : |c| * (2 * P) * L ^ j + 3 * P * L ^ j = (2 * |c| + 3) * P * L ^ j := by ring
  linarith

lemma probe_fallback {n T : ℕ} (hn : 1 ≤ n) (hnT : n ≤ T) (h : T / Bp n T < n) :
    (T : ℝ) ≤ 3 * ((n : ℝ) ^ ((1 : ℝ) / 3) * (T : ℝ) ^ ((2 : ℝ) / 3)) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast (show 1 ≤ T by omega)
  have hx1 := one_le_xr hn hnT
  have hB0 := Bp_pos hn hnT
  have hlt : T < n * Bp n T := by
    have := Nat.lt_div_mul_add (a := T) (b := Bp n T) hB0
    have : T / Bp n T + 1 ≤ n := h
    nlinarith
  have hltR : (T : ℝ) < n * Bp n T := by exact_mod_cast hlt
  have h2 : (T : ℝ) < 2 * n * xr n T := by
    have := Bp_le hn hnT; nlinarith
  have hx3 : xr n T ^ 3 * n = T := by
    unfold xr; rw [cube_rpow (by positivity)]; field_simp
  have h3 : (T : ℝ) ^ 3 < (2 * n * xr n T) ^ 3 := pow_lt_pow_left₀ h2 (by linarith) (by norm_num)
  have h4 : (T : ℝ) ^ 2 < 8 * n ^ 2 := by
    have : (2 * n * xr n T) ^ 3 = 8 * n ^ 2 * T := by rw [mul_pow, mul_pow, ← hx3]; ring
    rw [this] at h3
    nlinarith
  have h5 : (T : ℝ) ≤ 3 * n := by nlinarith
  have := n_le_P hn hnT
  linarith

end Pool.P0027

namespace Pool.P0027

open Pool.P0001 Pool.P0015 Pool.P0021

lemma memBits_probeMachine {n B : ℕ} (hB0 : 0 < B) (A : QMachine n 1) (hn : 0 < n) :
    (probeMachine hB0 A).memBits = A.memBits + 2 * Real.logb 2 n + Real.logb 2 B + 1 := by
  have h1 : (0 : ℝ) < Fintype.card A.State := by exact_mod_cast A.card_pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB0
  rw [Machine.memBits, card_probeMachine, QMachine.memBits]
  push_cast
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_mul (by positivity) (by positivity),
    Real.logb_mul (by positivity) (by positivity), Real.logb_mul (by positivity) (by positivity),
    Real.logb_self_eq_one (by norm_num)]
  ring

/-- **Main theorem.** Play-blind one-query learners with polylogarithmic memory and regret `Õ(√(n T))`
give homogeneous single-query machines with polylogarithmic memory and regret `Õ(n^{1/3} T^{2/3})`, for all
`1 ≤ n ≤ T`. -/
theorem probeRate_of_playBlindLearners (H : PlayBlindLearners) : ProbeRate := by
  obtain ⟨C, c, k, j, hH⟩ := H
  choose A hPB hMem hReg using hH
  have hBpos : ∀ n T : ℕ, 2 ≤ n → n ≤ T / Bp n T → 0 < Bp n T := by
    intro n T h h'
    rcases Nat.eq_zero_or_pos (Bp n T) with h0 | h0
    · rw [h0, Nat.div_zero] at h'; omega
    · exact h0
  let G : (n T : ℕ) → (h : 2 ≤ n ∧ n ≤ T / Bp n T) → Machine n := fun n T h =>
    (probeMachine (hBpos n T h.1 h.2) (A n (T / Bp n T) (by have := h.1; omega) h.2)).withClock T
  let F : Family := fun n T hn =>
    if h : 2 ≤ n ∧ n ≤ T / Bp n T then G n T h else @trivialMachine n ⟨by omega⟩
  refine ⟨F, ?_, ⟨|C| + 9, k + 1, ?_⟩, ⟨2 * |c| + 3, j, ?_⟩⟩
  · intro n T hn
    simp only [F]
    split_ifs with h
    · exact Machine.withClock_isHomogeneous _ _
    · exact ⟨fun _ _ => rfl, fun _ _ _ _ => rfl⟩
  · intro n T hn hnT
    simp only [F]
    split_ifs with h
    · simp only [G]
      obtain ⟨hn2, hnT'⟩ := h
      set B := Bp n T with hBdef
      set T' := T / B with hT'def
      set L := Real.log (n * T) with hLdef
      have hL : 1 ≤ L := one_le_log_nT hn2 hnT
      have hB0 : 0 < B := hBpos n T hn2 hnT'
      have hT'1 : 1 ≤ T' := by omega
      have hBT : B ≤ T := le_trans (Nat.le_mul_of_pos_left B (by omega)) (Nat.div_mul_le_self T B)
      have hT'T : T' ≤ T := Nat.div_le_self T B
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hlj0 : 0 ≤ Real.log (n * T') := Real.log_nonneg (by
        have : (1 : ℝ) ≤ T' := by exact_mod_cast hT'1
        nlinarith)
      have hljL : Real.log (n * T') ≤ L := Real.log_le_log (by
        have : (1 : ℝ) ≤ T' := by exact_mod_cast hT'1
        nlinarith) (by
        have : (T' : ℝ) ≤ T := by exact_mod_cast hT'T
        nlinarith)
      rw [Machine.memBits_withClock, memBits_probeMachine _ _ (by omega)]
      have hA := (hMem n T' (by omega) hnT').trans (mul_pow_le_abs (a := C) k hlj0 hljL)
      have hlogn : Real.logb 2 n ≤ 2 * L := (logb_two_le hn1).trans (by
        have := Real.log_le_log (by linarith) (show (n : ℝ) ≤ n * T by
          have : (1 : ℝ) ≤ T := by exact_mod_cast (le_trans hn hnT)
          nlinarith)
        linarith)
      have hlogB : Real.logb 2 B ≤ 2 * L := (logb_two_le (by exact_mod_cast hB0)).trans (by
        have := Real.log_le_log (by
          have : (1 : ℝ) ≤ B := by exact_mod_cast hB0
          linarith) (show (B : ℝ) ≤ n * T by
          have : (B : ℝ) ≤ T := by exact_mod_cast hBT
          nlinarith)
        linarith)
      have hlogT : Real.logb 2 ((T : ℝ) + 1) ≤ 2 * L := (logb_two_le (by
        have : (0 : ℝ) ≤ T := by positivity
        linarith)).trans (by
        have := Real.log_le_log (by positivity) (show (T : ℝ) + 1 ≤ n * T by
          have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
          have : (1 : ℝ) ≤ T := by exact_mod_cast (le_trans hn hnT)
          nlinarith)
        linarith)
      have hk : L ^ k ≤ L ^ (k + 1) := pow_le_pow_right₀ hL (by omega)
      have hL1 : L ≤ L ^ (k + 1) := by
        calc L = L ^ 1 := (pow_one L).symm
          _ ≤ L ^ (k + 1) := pow_le_pow_right₀ hL (by omega)
      have hΛ1 : 1 ≤ L ^ (k + 1) := one_le_pow₀ hL
      have hC := abs_nonneg C
      have e1 : |C| * L ^ k ≤ |C| * L ^ (k + 1) := mul_le_mul_of_nonneg_left hk hC
      have e2 : (|C| + 9) * L ^ (k + 1) = |C| * L ^ (k + 1) + 9 * L ^ (k + 1) := by ring
      linarith
    · have : (@trivialMachine n ⟨by omega⟩).memBits = 0 := by simp [Machine.memBits]
      rw [this]
      have hL0 : 0 ≤ Real.log (n * T) := Real.log_nonneg (by
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn
        have : (1 : ℝ) ≤ T := by exact_mod_cast (le_trans hn hnT)
        nlinarith)
      positivity
  · intro n T hn hnT ℓ
    simp only [F]
    split_ifs with h
    · simp only [G]
      obtain ⟨hn2, hnT'⟩ := h
      haveI : NeZero n := ⟨by omega⟩
      set B := Bp n T with hBdef
      set T' := T / B with hT'def
      have hB0 : 0 < B := hBpos n T hn2 hnT'
      have hT'1 : 1 ≤ T' := by omega
      have hT'T : T' ≤ T := Nat.div_le_self T B
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hL := one_le_log_nT hn2 hnT
      have hlj0 : 0 ≤ Real.log (n * T') := Real.log_nonneg (by
        have : (1 : ℝ) ≤ T' := by exact_mod_cast hT'1
        nlinarith)
      have hljL : Real.log (n * T') ≤ Real.log (n * T) := Real.log_le_log (by
        have : (1 : ℝ) ≤ T' := by exact_mod_cast hT'1
        nlinarith) (by
        have : (T' : ℝ) ≤ T := by exact_mod_cast hT'T
        nlinarith)
      rw [regret_withClock]
      have h1 := regret_le_regret_add
        (M := probeMachine hB0 (A n T' (by omega) hnT')) ℓ (Nat.div_mul_le_self T B)
      have h2 := regret_probeMachine_le hB0 (A n T' (by omega) hnT') (hPB n T' (by omega) hnT') T' _
        (hReg n T' (by omega) hnT') ℓ
      have h3 := probe_main_bound hn2 hnT c (Real.log (n * T)) j hL (Real.log (n * T')) hlj0 hljL
      linarith
    · rcases Nat.lt_or_ge n 2 with hn2 | hn2
      · obtain rfl : n = 1 := by omega
        rw [regret_one]
        have : 0 ≤ Real.log ((1 : ℕ) * T : ℝ) := Real.log_nonneg (by
          have : (1 : ℝ) ≤ T := by exact_mod_cast hnT
          simpa using this)
        positivity
      · have hlt : T / Bp n T < n := by
          by_contra hc; exact h ⟨hn2, by omega⟩
        have hfb := probe_fallback (by omega) hnT hlt
        have hreg := regret_le (@trivialMachine n ⟨by omega⟩) ℓ T
        have hL := one_le_log_nT hn2 hnT
        have hΛ : 1 ≤ Real.log (n * T) ^ j := one_le_pow₀ hL
        have hP : 0 ≤ (n : ℝ) ^ ((1 : ℝ) / 3) * (T : ℝ) ^ ((2 : ℝ) / 3) := by positivity
        have hc : 3 ≤ 2 * |c| + 3 := by have := abs_nonneg c; linarith
        have e1 : 3 * ((n : ℝ) ^ ((1 : ℝ) / 3) * (T : ℝ) ^ ((2 : ℝ) / 3)) ≤
            (2 * |c| + 3) * ((n : ℝ) ^ ((1 : ℝ) / 3) * (T : ℝ) ^ ((2 : ℝ) / 3)) := by nlinarith
        have e2 := mul_le_mul_of_nonneg_left hΛ (le_trans (by positivity) e1)
        nlinarith

end Pool.P0027
