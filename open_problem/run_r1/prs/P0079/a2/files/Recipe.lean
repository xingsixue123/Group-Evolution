import Pool.P0071.Regret
import Pool.P0079.Params

/-!
# The one-level K-query pool baseline with concrete parameters

`baseline_expected`: P0071's `expected_bound` with explicit polylogarithmic parameters (levels `Lp`, chain length
`Rp`, `Kp = 4Rp` merge iterations, filter probability `pp`, P0042's `kkp`/`M0p`, sampling threshold `s0p`, sub-pool
cap `Sp`, sampling probability `1/n`), all side conditions of P0071 and of P0063's `prob_pools_large_le`
discharged, and P0042's `delta` bounded by `delta_le`. The learner is still abstract (hypotheses `hA`, `hB`).
-/

open Finset Real Pool.P0030 Pool.P0034 Pool.P0042 Pool.P0052 Pool.P0061 Pool.P0062 Pool.P0048 Pool.P0071

namespace Pool.P0079

/-- Number of levels: `NE < 2^L`. -/
def Lp (NE : ℕ) : ℕ := Nat.log 2 NE + 1
/-- Chain length: `Bd·NE ≤ 2^(R-1)`. -/
def Rp (NE Bd : ℕ) : ℕ := Nat.log 2 (Bd * NE) + 2
/-- Merge iterations. -/
def Kp (NE Bd : ℕ) : ℕ := 4 * Rp NE Bd
/-- Filter probability. -/
noncomputable def pp (NE Bd : ℕ) : ℝ := 1 / (64 * Rp NE Bd * (Lp NE + 1))
/-- P0042's comparability threshold. -/
noncomputable def kkp (n NE Bd : ℕ) : ℕ :=
  ⌈((Rp NE Bd + 4) * log (NE * n + 1) + log (2 * Rp NE Bd)) / pp NE Bd⌉₊
/-- P0042's pool threshold. -/
noncomputable def M0p (n NE Bd : ℕ) : ℝ :=
  16 * Rp NE Bd + 4 * Rp NE Bd * kkp n NE Bd + 96 * Rp NE Bd * log (NE * n + 1)
/-- Sampling threshold. -/
noncomputable def s0p (NE : ℕ) : ℕ := ⌈2 * log (NE + 1)⌉₊ + 1
/-- Sub-pool cap. -/
noncomputable def Sp (n NE Bd : ℕ) : ℕ := ⌈M0p n NE Bd⌉₊ + s0p NE

theorem Rp_pos (NE Bd : ℕ) : 1 ≤ Rp NE Bd := by unfold Rp; omega

theorem log_nn (NE n : ℕ) : 0 ≤ log ((NE : ℝ) * n + 1) :=
  log_nonneg (by have : (0:ℝ) ≤ NE * n := by positivity
                 linarith)

theorem M0p_nonneg (n NE Bd : ℕ) : 0 ≤ M0p n NE Bd := by
  unfold M0p
  have := log_nn NE n
  positivity

theorem NE_lt_pow (NE : ℕ) : NE < 2 ^ Lp NE := Nat.lt_pow_succ_log_self (by norm_num) NE

theorem Tmax_le (NE Bd : ℕ) : (Bd * NE : ℝ) ≤ 2 ^ (Rp NE Bd - 1) * 1 := by
  have h := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (Bd * NE)
  have : Rp NE Bd - 1 = Nat.log 2 (Bd * NE) + 1 := by unfold Rp; omega
  rw [this, mul_one]
  exact_mod_cast h.le

theorem pp_pos (NE Bd : ℕ) : 0 < pp NE Bd := by
  unfold pp; have := Rp_pos NE Bd; positivity

theorem pp_le_one (NE Bd : ℕ) : pp NE Bd ≤ 1 := by
  unfold pp
  have h1 : (1 : ℝ) ≤ Rp NE Bd := by exact_mod_cast Rp_pos NE Bd
  rw [div_le_one (by positivity)]
  have : (1 : ℝ) ≤ (Lp NE : ℝ) + 1 := by linarith [(Nat.cast_nonneg (Lp NE) : (0:ℝ) ≤ _)]
  nlinarith

theorem hp_cond (NE Bd : ℕ) : pp NE Bd * (exp 1 - 1) ≤ 1 / (32 * Rp NE Bd) := by
  unfold pp
  have hR : (1 : ℝ) ≤ Rp NE Bd := by exact_mod_cast Rp_pos NE Bd
  have hL : (1 : ℝ) ≤ (Lp NE : ℝ) + 1 := by linarith [(Nat.cast_nonneg (Lp NE) : (0:ℝ) ≤ _)]
  have he : exp 1 - 1 ≤ 2 := by linarith [exp_one_lt_d9]
  rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- The opportunity probability is at least `ps/2`. -/
theorem pi_ge (n NE Bd : ℕ) {ps : ℝ} (hps : 0 ≤ ps) :
    ps / 2 ≤ ps * (1 - pp NE Bd) ^ (Kp NE Bd * (2 * Lp NE + NE / 2 ^ Lp NE + 1)) := by
  have hdiv : NE / 2 ^ Lp NE = 0 := Nat.div_eq_of_lt (NE_lt_pow NE)
  rw [hdiv, add_zero]
  have hm : pp NE Bd * ((Kp NE Bd * (2 * Lp NE + 1) : ℕ) : ℝ) ≤ 1 / 2 := by
    unfold pp Kp
    have hR : (0 : ℝ) < Rp NE Bd := by exact_mod_cast Rp_pos NE Bd
    have hL0 : (0 : ℝ) ≤ Lp NE := Nat.cast_nonneg _
    push_cast
    rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have := one_sub_pow_ge_half (pp_pos NE Bd).le (pp_le_one NE Bd) hm
  nlinarith


/-- Copies entering at epoch `a < NE`: exactly `n`. -/
theorem card_ent (n NE : ℕ) {a : ℕ} (ha : a < NE) :
    (univ.filter (fun c : Copy n NE => ent n NE c = a)).card = n := by
  classical
  have himg : univ.filter (fun c : Copy n NE => ent n NE c = a) = univ.image (fun i : Fin n => cp ⟨a, ha⟩ i) := by
    ext c
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · intro hc
      have hn : 0 < n := by
        rcases Nat.eq_zero_or_pos n with h | h
        · subst h; have := c.isLt; simp at this
        · exact h
      refine ⟨⟨c.val % n, Nat.mod_lt _ hn⟩, ?_⟩
      apply Fin.ext
      simp only [cp]
      unfold ent at hc
      rw [← hc]
      exact (Nat.div_add_mod' c.val n)
    · rintro ⟨i, rfl⟩; exact ent_cp n NE
  rw [himg, card_image_of_injective _ (fun i j h => by
    have := congrArg Fin.val h
    simp only [cp] at this
    exact Fin.ext (by omega)), card_univ, Fintype.card_fin]


open Classical in
/-- **The one-level K-query baseline with concrete parameters (abstract learner).** With `ps = 1/n`, filter
probability `pp`, levels `Lp`, chain length `Rp`, `Kp` iterations and sub-pool cap `Sp`, any learner within `Rh` of
every start-pool copy and within `Bd` of the comparator in each epoch has expected regret (in epoch-loss units,
epoch losses in `[0, Bd]`) at most
`(1 + Rh)·NE + 2n·Bd·(Lp+2)(Sp+1) + Bd·NE·(NE·e^{e-2-s0} + NE·(Lp+1)·Kp·2(NE·n+1)^{-3})`. -/
theorem baseline_expected (n NE Bd : ℕ) (hn : 1 ≤ n) (ep : ℕ → Copy n NE → ℝ)
    (hep0 : ∀ u c, 0 ≤ ep u c) (hep1 : ∀ u c, ep u c ≤ Bd)
    (istar : Fin n) (g : ℕ → ℝ) (hg : ∀ u (a : Fin NE), ep u (cp a istar) = g u)
    (A : (J n NE (Lp NE) (Kp NE Bd) → Bool) → ℕ → ℝ) (Rh : ℝ) (hRh : 0 ≤ Rh)
    (hA : ∀ ω u f, InP (spω (L := Lp NE) (K := Kp NE Bd) 1 (Rp NE Bd) ep ω u) f → A ω u ≤ ep u f + Rh)
    (hB : ∀ ω u, A ω u - g u ≤ Bd) :
    ∑ ω : J n NE (Lp NE) (Kp NE Bd) → Bool, wtv (pJ (1 / (n : ℝ)) (pp NE Bd)) ω *
        ∑ u ∈ range NE, (A ω u - g u) ≤
      (1 + Rh) * NE + 2 * n * Bd * ((Lp NE + 2) * (Sp n NE Bd + 1) : ℕ) +
      Bd * NE * (NE * exp (exp 1 - 2 - s0p NE) +
        NE * (Lp NE + 1) * Kp NE Bd * (2 * exp (-(3 * log ((NE * n : ℕ) + 1))))) := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hps0 : (0 : ℝ) < 1 / (n : ℝ) := by positivity
  have hps1 : 1 / (n : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; exact hnR
  have hq0 := (pp_pos NE Bd).le
  have hq1 : pp NE Bd < 1 := by
    have h := hp_cond NE Bd
    have hR : (1 : ℝ) ≤ Rp NE Bd := by exact_mod_cast Rp_pos NE Bd
    have he : (1 : ℝ) < exp 1 - 1 := by linarith [exp_one_gt_d9]
    have h2 : 1 / (32 * (Rp NE Bd : ℝ)) ≤ 1 / 32 := by
      apply div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    nlinarith [pp_pos NE Bd]
  have hmain := expected_bound (L := Lp NE) (K := Kp NE Bd) (1 : ℝ) (Rp NE Bd) ep istar g A Rh (Bd : ℝ)
    (Sp n NE Bd) zero_le_one hRh (by positivity) hg hps0 hps1 hq0 hq1 hA hB
  rw [notGood_eq] at hmain
  -- bad-run probability via P0063
  have hρ := rho_half (Rp_pos NE Bd)
  have hS1 : M0p n NE Bd ≤ (Sp n NE Bd : ℝ) := by
    unfold Sp; push_cast; linarith [Nat.le_ceil (M0p n NE Bd), (Nat.cast_nonneg (s0p NE) : (0:ℝ) ≤ _)]
  have hS2 : (s0p NE : ℝ) ≤ (Sp n NE Bd : ℝ) := by
    unfold Sp; push_cast; linarith [Nat.le_ceil (M0p n NE Bd),
      M0p_nonneg n NE Bd]
  have hprob := Pool.P0063.prob_pools_large_le (ent n NE) (cumL ep) (1 : ℝ) (Rp NE Bd) (Kp NE Bd) (levPR (Lp NE))
    (M0p n NE Bd) (kkp n NE Bd) (NE := NE) (Lt := Lp NE) (ps := 1 / (n : ℝ)) (p := pp NE Bd)
    ⟨hps0.le, hps1⟩ hq0 (pp_le_one NE Bd) (ent_mono n NE) ((Bd : ℝ) * NE)
    (fun i a b hab hb => by
      rw [Lint_cumL ep i hab]
      refine ⟨sum_nonneg fun u _ => hep0 u i, ?_⟩
      calc ∑ u ∈ Ico a b, ep u i ≤ ∑ u ∈ Ico a b, (Bd : ℝ) := sum_le_sum fun u _ => hep1 u i
        _ = (b - a : ℕ) * (Bd : ℝ) := by simp
        _ ≤ (Bd : ℝ) * NE := by
          rw [mul_comm]; apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact_mod_cast (by omega : b - a ≤ NE))
    (Rp_pos NE Bd) (Tmax_le NE Bd)
    (by unfold M0p; have := Rp_pos NE Bd; push_cast; nlinarith [(Nat.cast_nonneg (kkp n NE Bd) : (0:ℝ) ≤ _),
      Real.log_nonneg (show (1:ℝ) ≤ NE * n + 1 by have : (0:ℝ) ≤ NE * n := (by positivity); linarith)])
    (by unfold M0p; have := Rp_pos NE Bd; push_cast; nlinarith [
      Real.log_nonneg (show (1:ℝ) ≤ NE * n + 1 by have : (0:ℝ) ≤ NE * n := (by positivity); linarith)])
    (hp_cond NE Bd) (fun a _ => levPR_le _ a) (s0p NE) (exp (exp 1 - 2 - s0p NE))
    (fun a ha => by
      have h := Pool.P0063.sample_tail_le ⟨hps0.le, hps1⟩ (univ.filter (fun c : Copy n NE => ent n NE c = a)) (s0p NE)
      rw [card_ent n NE ha] at h ⊢
      refine h.trans (le_of_eq ?_)
      congr 1
      field_simp
      ring)
    (Sp n NE Bd : ℝ) hS1 hS2 (by unfold Kp; nlinarith)
  -- delta small
  have hdelta := delta_le (N := Fintype.card (Copy n NE)) (L := Rp NE Bd) (k := kkp n NE Bd)
    (p := pp NE Bd) (M0 := M0p n NE Bd) (c := 3) (Rp_pos NE Bd) hq0 (pp_le_one NE Bd) ?_ ?_
  rotate_left
  · rw [Fintype.card_fin]
    have hk := Nat.le_ceil (((Rp NE Bd + 4) * log (NE * n + 1) + log (2 * Rp NE Bd)) / pp NE Bd)
    unfold kkp
    rw [div_le_iff₀ (pp_pos NE Bd)] at hk
    push_cast at hk ⊢
    nlinarith
  · rw [Fintype.card_fin]; unfold M0p; push_cast
    have := Rp_pos NE Bd
    nlinarith [(Nat.cast_nonneg (kkp n NE Bd) : (0:ℝ) ≤ _),
      Real.log_nonneg (show (1:ℝ) ≤ NE * n + 1 by have : (0:ℝ) ≤ NE * n := (by positivity); linarith)]
  rw [Fintype.card_fin] at hdelta hprob
  -- assemble
  have hpi := pi_ge n NE Bd (ps := 1 / (n : ℝ)) hps0.le
  set ppi := 1 / (n : ℝ) * (1 - pp NE Bd) ^ (Kp NE Bd * (2 * Lp NE + NE / 2 ^ Lp NE + 1))
  have hppos : 0 < ppi := lt_of_lt_of_le (by positivity) hpi
  have hfrac : (((Lp NE + 2) * (Sp n NE Bd + 1) : ℕ) : ℝ) / ppi ≤
      2 * n * (((Lp NE + 2) * (Sp n NE Bd + 1) : ℕ) : ℝ) := by
    rw [div_le_iff₀ hppos]
    have : 1 / (2 * (n : ℝ))  ≤ ppi := by
      calc 1 / (2 * (n : ℝ)) = 1 / (n : ℝ) / 2 := by ring
        _ ≤ ppi := hpi
    have h0 : (0 : ℝ) ≤ (((Lp NE + 2) * (Sp n NE Bd + 1) : ℕ) : ℝ) := by positivity
    calc (((Lp NE + 2) * (Sp n NE Bd + 1) : ℕ) : ℝ)
        = 2 * n * (((Lp NE + 2) * (Sp n NE Bd + 1) : ℕ) : ℝ) * (1 / (2 * (n : ℝ))) := by
          field_simp
      _ ≤ 2 * n * (((Lp NE + 2) * (Sp n NE Bd + 1) : ℕ) : ℝ) * ppi :=
          mul_le_mul_of_nonneg_left this (by positivity)
  have hdel2 : (NE : ℝ) * (Lp NE + 1) * (Kp NE Bd) * Pool.P0042.delta (NE * n) (pp NE Bd) (Rp NE Bd) (kkp n NE Bd)
      (M0p n NE Bd) ≤ NE * (Lp NE + 1) * Kp NE Bd * (2 * exp (-(3 * log ((NE * n : ℕ) + 1)))) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    push_cast at hdelta ⊢
    exact hdelta
  have hBd : (0 : ℝ) ≤ Bd := Nat.cast_nonneg _
  have h1 := mul_le_mul_of_nonneg_left hfrac hBd
  have h2 := mul_le_mul_of_nonneg_left hprob (show (0 : ℝ) ≤ Bd * NE by positivity)
  have h3 := mul_le_mul_of_nonneg_left hdel2 (show (0 : ℝ) ≤ Bd * NE by positivity)
  push_cast at hmain h1 h2 h3 ⊢
  nlinarith

end Pool.P0079
