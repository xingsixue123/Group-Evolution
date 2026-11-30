import Pool.P0123.Arith
import Pool.P0123.Statement
import Pool.P0021.Proof

/-!
# The final bounds and the main theorems

* `kT_le_log` (`k ≤ 3 log(nT)`), `NE_le_twoT`, `sqrt_NE_le`.
* **`regret_final`**: for `2 ≤ n ≤ T`, `regret ≤ 6·10¹⁵·√(nT)·log(nT)¹⁵` on every loss sequence.
* `MM_le`, `HB_le`, `inner_le`, **`memBits_T`**: memory `≤ 3.7·10¹²·k²⁵` bits (P0104's `memBits_mach_le`).
* `trivQ`, `trivQ_memBits`, `regret_one` (one arm: regret `0`).
* **`explicitKQuery`**, **`kQueryLearners`** (P0021's hypothesis), **`blockRate`** (P0021's conclusion).
-/

open Finset Real Pool.P0001 Pool.P0015 Pool.P0104 Pool.P0113

namespace Pool.P0123

section Logs

variable {n T : ℕ}

theorem two_pow_log_le (T : ℕ) (hT : 1 ≤ T) : (2 : ℝ) ^ Nat.log 2 T ≤ T := by
  exact_mod_cast Nat.pow_log_le_self 2 (by omega)

theorem kT_le_log (h2 : 2 ≤ T) (hn : 1 ≤ n) : (kT T : ℝ) ≤ 3 * Real.log (n * T) := by
  have hl2 : (0.69 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hTpos : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  have hlogT : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) (by exact_mod_cast h2)
  have hm : (Nat.log 2 T : ℝ) * Real.log 2 ≤ Real.log T := by
    have := Real.log_le_log (by positivity) (two_pow_log_le T (by omega))
    rwa [Real.log_pow] at this
  have hnT : Real.log T ≤ Real.log (n * T) := by
    apply Real.log_le_log hTpos
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  unfold kT; push_cast
  -- log₂ T ≤ log T / log 2 ≤ 1.45 log T and 1 ≤ 1.45 log T
  have h1 : (Nat.log 2 T : ℝ) ≤ Real.log T / Real.log 2 := by
    rw [le_div_iff₀ (by linarith)]; exact hm
  have h2' : Real.log T / Real.log 2 ≤ Real.log T / 0.69 := by
    apply div_le_div_of_nonneg_left (by linarith) (by norm_num) hl2.le
  have h3 : (1 : ℝ) ≤ Real.log T / 0.69 := by rw [le_div_iff₀ (by norm_num)]; linarith
  have h4 : Real.log T / 0.69 ≤ 1.45 * Real.log T := by
    rw [div_le_iff₀ (by norm_num)]; nlinarith
  linarith

theorem NE_le_twoT (hT : 1 ≤ T) : (NEf T : ℝ) ≤ 2 * T := by
  unfold NEf kT; push_cast
  rw [pow_succ]
  have := two_pow_log_le T hT
  linarith

theorem sqrt_NE_le (hn : 1 ≤ n) (hT : 1 ≤ T) : Real.sqrt (n * NEf T) ≤ 2 * Real.sqrt (n * T) := by
  have h := NE_le_twoT hT
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  calc Real.sqrt (n * NEf T) ≤ Real.sqrt (2 * (n * T)) := Real.sqrt_le_sqrt (by nlinarith)
    _ = Real.sqrt 2 * Real.sqrt (n * T) := Real.sqrt_mul (by norm_num) _
    _ ≤ 2 * Real.sqrt (n * T) := by
        gcongr
        rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by norm_num)

end Logs

section Final

variable {n T : ℕ} [NeZero n]

/-- **Regret of the concrete machine**: `≤ 6·10¹⁵·√(nT)·log(nT)¹⁵` for `2 ≤ n ≤ T`. -/
theorem regret_final (hn : 2 ≤ n) (hnT : n ≤ T) (ℓ : LossSeq n) :
    (machT n T (by omega) hnT).toQ.regret ℓ T ≤ 6 * 10 ^ 15 * Real.sqrt (n * T) * Real.log (n * T) ^ 15 := by
  have h2 : 2 ≤ T := le_trans hn hnT
  have h1 := regretT (by omega) hnT ℓ
  have hB := Bnd_le h2 (by omega) hnT
  have hk := kT_le_log h2 (show 1 ≤ n by omega)
  have hsq := sqrt_NE_le (show 1 ≤ n by omega) (show 1 ≤ T by omega)
  have hk0 : (0 : ℝ) ≤ kT T := Nat.cast_nonneg _
  have hk15 : (kT T : ℝ) ^ 15 ≤ (3 * Real.log (n * T)) ^ 15 := pow_le_pow_left₀ hk0 hk 15
  have hs0 : 0 ≤ Real.sqrt ((n : ℝ) * NEf T) := Real.sqrt_nonneg _
  have hst0 : 0 ≤ Real.sqrt ((n : ℝ) * T) := Real.sqrt_nonneg _
  have hlog0 : 0 ≤ Real.log ((n : ℝ) * T) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have : (1 : ℝ) ≤ T := by exact_mod_cast (show 1 ≤ T by omega)
    nlinarith)
  calc (machT n T (by omega) hnT).toQ.regret ℓ T ≤ Bnd n T := h1
    _ ≤ 2 * 10 ^ 8 * (kT T : ℝ) ^ 15 * Real.sqrt (n * NEf T) := hB
    _ ≤ 2 * 10 ^ 8 * (3 * Real.log (n * T)) ^ 15 * (2 * Real.sqrt (n * T)) := by gcongr
    _ = 4 * 10 ^ 8 * 3 ^ 15 * Real.sqrt (n * T) * Real.log (n * T) ^ 15 := by ring
    _ ≤ 6 * 10 ^ 15 * Real.sqrt (n * T) * Real.log (n * T) ^ 15 := by
        have hc : (4 * 10 ^ 8 * 3 ^ 15 : ℝ) ≤ 6 * 10 ^ 15 := by norm_num
        have := mul_le_mul_of_nonneg_right hc hst0
        exact mul_le_mul_of_nonneg_right this (pow_nonneg hlog0 15)

end Final

section Memory

variable {n T : ℕ} [NeZero n]

theorem MM_le (hn : 1 ≤ n) (hnT : n ≤ T) : MMf n T ≤ NEf T * NEf T + NEf T := by
  unfold MMf
  apply Nat.ceil_le.2
  have hNE : (n : ℝ) ≤ NEf T := by exact_mod_cast (n_lt_NE hnT).le
  have hNEpos : (0 : ℝ) < NEf T := by exact_mod_cast NE_pos T
  have hη1 : ηf n T ≤ 1 := by
    unfold ηf; rw [Real.sqrt_le_one]; rw [div_le_one hNEpos]; exact hNE
  have hη0 : 0 ≤ ηf n T := Real.sqrt_nonneg _
  have hδ : ηf n T * 1 / δf T = ηf n T * NEf T := by unfold δf; field_simp
  rw [hδ]; push_cast
  have hNN : (0 : ℝ) ≤ (NEf T : ℝ) * NEf T := by positivity
  have := mul_le_mul_of_nonneg_right hη1 hNN
  calc (NEf T : ℝ) * (ηf n T * NEf T + 1 / 2) = ηf n T * ((NEf T : ℝ) * NEf T) + NEf T / 2 := by ring
    _ ≤ 1 * ((NEf T : ℝ) * NEf T) + NEf T := by linarith
    _ = (NEf T : ℝ) * NEf T + NEf T := by ring

theorem HB_le (h2 : 2 ≤ T) (hn : 1 ≤ n) (hnT : n ≤ T) :
    (prmT n T).HB ≤ 2 ^ (4 * kT T * (kT T + 1)) := by
  have hk := kT_ge h2
  show ((NEf T + 1) * (MMf n T + 1)) ^ (kT T + 1) ≤ _
  have hMM := MM_le hn hnT
  have hbase : (NEf T + 1) * (MMf n T + 1) ≤ 2 ^ (4 * kT T) := by
    have e : 2 ^ (4 * kT T) = 2 ^ kT T * 2 ^ kT T * 2 ^ kT T * 2 ^ kT T := by
      rw [← pow_add, ← pow_add, ← pow_add]; ring_nf
    rw [e]
    have h1 : NEf T + 1 ≤ 2 * 2 ^ kT T := by unfold NEf; have := Nat.one_le_two_pow (n := kT T); omega
    have h2' : MMf n T + 1 ≤ 2 * (2 ^ kT T * 2 ^ kT T) := by
      unfold NEf at hMM
      have h22 : 2 ≤ 2 ^ kT T := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ kT T := Nat.pow_le_pow_right (by norm_num) (by omega)
      have : 2 * 2 ^ kT T ≤ 2 ^ kT T * 2 ^ kT T := Nat.mul_le_mul_right _ h22
      omega
    have h4 : 4 ≤ 2 ^ kT T := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ kT T := Nat.pow_le_pow_right (by norm_num) hk
    calc (NEf T + 1) * (MMf n T + 1) ≤ (2 * 2 ^ kT T) * (2 * (2 ^ kT T * 2 ^ kT T)) := Nat.mul_le_mul h1 h2'
      _ = 4 * (2 ^ kT T * 2 ^ kT T * 2 ^ kT T) := by ring
      _ ≤ 2 ^ kT T * (2 ^ kT T * 2 ^ kT T * 2 ^ kT T) := Nat.mul_le_mul_right _ h4
      _ = _ := by ring
  calc ((NEf T + 1) * (MMf n T + 1)) ^ (kT T + 1) ≤ (2 ^ (4 * kT T)) ^ (kT T + 1) := Nat.pow_le_pow_left hbase _
    _ = 2 ^ (4 * kT T * (kT T + 1)) := by rw [← pow_mul]

theorem inner_le (h2 : 2 ≤ T) (hn : 1 ≤ n) (hnT : n ≤ T) :
    Fintype.card (Cpy n T) * 2 ^ ((prmT n T).Lt + 1) * (prmT n T).HB + 1 ≤ 2 ^ (11 * kT T ^ 2) := by
  have hk := kT_ge h2
  have hcard : Fintype.card (Cpy n T) = Nf n T := Fintype.card_fin _
  rw [hcard]
  have hN := Nf_succ_le hnT
  have hLt : (prmT n T).Lt + 1 = Df n T * Lvf T := by
    show Df n T * Lvf T - 1 + 1 = _
    have : 1 ≤ Df n T * Lvf T := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by have := Df_ge hn hnT; omega)
      (by unfold Lvf; omega))
    omega
  rw [hLt]
  have hDL : Df n T * Lvf T ≤ 3 * kT T ^ 2 := by
    have := Df_le n T; unfold Lvf
    have : Df n T * (kT T + 2) ≤ (kT T + 1) * (kT T + 2) := Nat.mul_le_mul_right _ this
    nlinarith
  have hHB := HB_le h2 hn hnT
  have hX : 1 ≤ 2 ^ (Df n T * Lvf T) * (prmT n T).HB :=
    Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by positivity) (by unfold Prm.HB; positivity))
  have step1 : Nf n T * 2 ^ (Df n T * Lvf T) * (prmT n T).HB + 1 ≤
      2 ^ (3 * kT T) * (2 ^ (Df n T * Lvf T) * (prmT n T).HB) := by
    have : Nf n T ≤ 2 ^ (3 * kT T) - 1 := by omega
    have h3 : 1 ≤ 2 ^ (3 * kT T) := Nat.one_le_two_pow
    calc Nf n T * 2 ^ (Df n T * Lvf T) * (prmT n T).HB + 1
        = Nf n T * (2 ^ (Df n T * Lvf T) * (prmT n T).HB) + 1 := by ring
      _ ≤ (2 ^ (3 * kT T) - 1) * (2 ^ (Df n T * Lvf T) * (prmT n T).HB) + 1 * (2 ^ (Df n T * Lvf T) * (prmT n T).HB) := by
          gcongr; omega
      _ = 2 ^ (3 * kT T) * (2 ^ (Df n T * Lvf T) * (prmT n T).HB) := by
          rw [← Nat.add_mul, Nat.sub_add_cancel h3]
  refine step1.trans ?_
  calc 2 ^ (3 * kT T) * (2 ^ (Df n T * Lvf T) * (prmT n T).HB)
      ≤ 2 ^ (3 * kT T) * (2 ^ (3 * kT T ^ 2) * 2 ^ (4 * kT T * (kT T + 1))) := by
        gcongr
    _ = 2 ^ (3 * kT T + 3 * kT T ^ 2 + 4 * kT T * (kT T + 1)) := by rw [← pow_add, ← pow_add]; ring_nf
    _ ≤ 2 ^ (11 * kT T ^ 2) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

theorem memBits_T (h2 : 2 ≤ T) (hn : 1 ≤ n) (hnT : n ≤ T) :
    (machT n T hn hnT).toQ.memBits ≤ 3700000000000 * (kT T : ℝ) ^ 25 := by
  have hk : (2 : ℝ) ≤ kT T := by exact_mod_cast kT_ge h2
  have hk1 : (1 : ℝ) ≤ kT T := by linarith
  have hmem := memBits_mach_le (prmT n T) (ps := 1 / n) (q := qf n T) (ps_mem hn)
    ⟨(qf_pos hn hnT).le, (qf_lt_one hn hnT).le⟩
  have hin := inner_le h2 hn hnT
  have hlog1 : Real.logb 2 ((Fintype.card (Cpy n T) : ℝ) * 2 ^ ((prmT n T).Lt + 1) * (prmT n T).HB + 1) ≤
      11 * kT T ^ 2 := by
    have hpos : (0 : ℝ) < (Fintype.card (Cpy n T) : ℝ) * 2 ^ ((prmT n T).Lt + 1) * (prmT n T).HB + 1 := by positivity
    calc Real.logb 2 ((Fintype.card (Cpy n T) : ℝ) * 2 ^ ((prmT n T).Lt + 1) * (prmT n T).HB + 1)
        ≤ Real.logb 2 ((2 : ℝ) ^ (11 * kT T ^ 2)) :=
          Real.logb_le_logb_of_le (by norm_num) hpos (by exact_mod_cast hin)
      _ = 11 * kT T ^ 2 := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; push_cast; ring
  have hlog2 : Real.logb 2 (((prmT n T).TT : ℝ) + 1) ≤ 2 * kT T := by
    have hTT : (prmT n T).TT + 1 ≤ 2 ^ (kT T + 1) := by
      show NEf T + 1 ≤ _; unfold NEf; rw [pow_succ]; have := Nat.one_le_two_pow (n := kT T); omega
    calc Real.logb 2 (((prmT n T).TT : ℝ) + 1) ≤ Real.logb 2 ((2 : ℝ) ^ (kT T + 1)) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast hTT)
      _ = kT T + 1 := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; push_cast; ring
      _ ≤ 2 * kT T := by linarith
  have hNs := Ns_le h2 hn hnT
  have hNs0 : (0 : ℝ) ≤ Nsf n T := Nat.cast_nonneg _
  have hlog10 : 0 ≤ Real.logb 2 ((Fintype.card (Cpy n T) : ℝ) * 2 ^ ((prmT n T).Lt + 1) * (prmT n T).HB + 1) :=
    Real.logb_nonneg (by norm_num) (by
      have : (0 : ℝ) ≤ (Fintype.card (Cpy n T) : ℝ) * 2 ^ ((prmT n T).Lt + 1) * (prmT n T).HB := by positivity
      linarith)
  have hlog20 : 0 ≤ Real.logb 2 (((prmT n T).TT : ℝ) + 1) :=
    Real.logb_nonneg (by norm_num) (by have : (0 : ℝ) ≤ (prmT n T).TT := Nat.cast_nonneg _; linarith)
  have hNs' : ((prmT n T).Ns : ℝ) = Nsf n T := rfl
  have e1 : ((prmT n T).Ns : ℝ) * Real.logb 2 ((Fintype.card (Cpy n T) : ℝ) * 2 ^ ((prmT n T).Lt + 1) *
      (prmT n T).HB + 1) ≤ 1350000 * kT T ^ 12 * (11 * kT T ^ 2) := by
    rw [hNs']; exact mul_le_mul hNs hlog1 hlog10 (by positivity)
  have e2 : (((prmT n T).Ns * (prmT n T).Ns : ℕ) : ℝ) * Real.logb 2 (((prmT n T).TT : ℝ) + 1) ≤
      (1350000 * kT T ^ 12) * (1350000 * kT T ^ 12) * (2 * kT T) := by
    push_cast; rw [hNs']
    exact mul_le_mul (mul_le_mul hNs hNs hNs0 (by positivity)) hlog2 hlog20 (by positivity)
  have p14 : (kT T : ℝ) ^ 14 ≤ kT T ^ 25 := pow_le_pow_right₀ hk1 (by norm_num)
  have : (1350000 * (kT T : ℝ) ^ 12) * (1350000 * kT T ^ 12) * (2 * kT T) = 3645000000000 * kT T ^ 25 := by ring
  have : 1350000 * (kT T : ℝ) ^ 12 * (11 * kT T ^ 2) = 14850000 * kT T ^ 14 := by ring
  have hfin : (machT n T hn hnT).toQ.memBits ≤ 14850000 * (kT T : ℝ) ^ 14 + 3645000000000 * kT T ^ 25 := by
    unfold machT
    refine hmem.trans ?_
    linarith only [e1, e2, this, ‹(1350000 * (kT T : ℝ) ^ 12) * (1350000 * kT T ^ 12) * (2 * kT T) =
      3645000000000 * kT T ^ 25›]
  have hk25 : (0 : ℝ) ≤ kT T ^ 25 := by positivity
  linarith only [hfin, p14, hk25]

end Memory

end Pool.P0123

open Finset Real Pool.P0001 Pool.P0015

namespace Pool.P0123

/-- A one-state K-query machine with no queries, playing arm `0`. -/
noncomputable def trivQ (n : ℕ) [NeZero n] : QMachine n 0 where
  State := Unit
  init := PMF.pure ()
  act _ _ := PMF.pure (⟨0, NeZero.pos n⟩, Fin.elim0)
  next _ _ _ _ := PMF.pure ()

theorem trivQ_memBits (n : ℕ) [NeZero n] : (trivQ n).memBits = 0 := by
  unfold QMachine.memBits
  show Real.logb 2 (Fintype.card Unit) = 0
  simp

/-- With one arm, every K-query machine has regret `0`. -/
theorem regret_one {K : ℕ} (A : QMachine 1 K) (ℓ : LossSeq 1) (T : ℕ) : A.regret ℓ T = 0 := by
  unfold QMachine.regret
  have hexp : ∀ t, A.expLoss ℓ t = ((ℓ t 0).toNat : ℝ) := by
    intro t
    unfold QMachine.expLoss
    rw [Fin.sum_univ_one]
    have h1 := Pool.P0015.sum_toReal (A.armDist ℓ t)
    rw [Fin.sum_univ_one] at h1
    rw [h1, one_mul]
  have hbest : bestLoss ℓ T = cumLoss ℓ T 0 := by
    unfold bestLoss
    rw [ciInf_unique]; rfl
  simp only [hexp, hbest, cumLoss, sub_self]

end Pool.P0123

namespace Pool.P0123

/-- **Explicit K-query learners** (the statement `ExplicitKQuery` of `Statement.lean`): the threaded
Peng–Rubinstein machine of P0104/P0113/P0116 with the parameters `prmT` for `n ≥ 2`, a trivial machine for `n = 1`. -/
theorem explicitKQuery : ExplicitKQuery := by
  intro n T hn hnT
  have hlog0 : 0 ≤ Real.log ((n : ℝ) * T) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have : (1 : ℝ) ≤ T := by exact_mod_cast (le_trans hn hnT)
    nlinarith)
  rcases Nat.lt_or_ge n 2 with h1 | h2
  · have hn1 : n = 1 := by omega
    subst hn1
    refine ⟨0, trivQ 1, ?_, ?_, ?_⟩
    · simp only [Nat.cast_zero]; positivity
    · rw [trivQ_memBits]; positivity
    · intro ℓ; rw [regret_one]; positivity
  · haveI : NeZero n := ⟨by omega⟩
    have hT2 : 2 ≤ T := le_trans h2 hnT
    have hk := kT_le_log hT2 hn
    have hk0 : (0 : ℝ) ≤ kT T := Nat.cast_nonneg _
    refine ⟨Nsf n T, (machT n T hn hnT).toQ, ?_, ?_, ?_⟩
    · have hNs := Ns_le hT2 hn hnT
      have h12 : (kT T : ℝ) ^ 12 ≤ (3 * Real.log (n * T)) ^ 12 := pow_le_pow_left₀ hk0 hk 12
      calc (Nsf n T : ℝ) ≤ 1350000 * kT T ^ 12 := hNs
        _ ≤ 1350000 * (3 * Real.log (n * T)) ^ 12 := by gcongr
        _ = 1350000 * 3 ^ 12 * Real.log (n * T) ^ 12 := by ring
        _ ≤ 10 ^ 12 * Real.log (n * T) ^ 12 := by
            apply mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg hlog0 _)
    · have hm := memBits_T hT2 hn hnT
      have h25 : (kT T : ℝ) ^ 25 ≤ (3 * Real.log (n * T)) ^ 25 := pow_le_pow_left₀ hk0 hk 25
      calc (machT n T hn hnT).toQ.memBits ≤ 3700000000000 * kT T ^ 25 := hm
        _ ≤ 3700000000000 * (3 * Real.log (n * T)) ^ 25 := by gcongr
        _ = 3700000000000 * 3 ^ 25 * Real.log (n * T) ^ 25 := by ring
        _ ≤ 4 * 10 ^ 24 * Real.log (n * T) ^ 25 := by
            apply mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg hlog0 _)
    · intro ℓ
      exact regret_final h2 hnT ℓ

/-- **P0021's hypothesis holds.** -/
theorem kQueryLearners : Pool.P0021.KQueryLearners :=
  ⟨10 ^ 12, 4 * 10 ^ 24, 6 * 10 ^ 15, 12, 25, 15, explicitKQuery⟩

/-- **Unconditional block rate** (P0021's conclusion): homogeneous single-query machines with polylogarithmic
memory and regret `O((n^{1/3}T^{2/3} + n√T)·polylog(nT))`. -/
theorem blockRate : Pool.P0021.BlockRate := Pool.P0021.blockRate_of_kQueryLearners kQueryLearners

end Pool.P0123
