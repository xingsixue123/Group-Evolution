import Pool.P0206.Correspondence
import Pool.P0201.Tests
/-!
# Tests for the correspondence
P0201's test instance with the round-kind law replaced by P0194's weights (`wB = wE = 1/4`, slot weight `1/2`) and caps
for `9` process rounds: `MPar.Intended` holds (non-vacuity), every start pool fits, and `act_run_of_intended` gives the
machine's arm at every process round `u < 9`. Negative control: P0201's original instance (kind law concentrated on the
slot) is NOT in the intended regime. -/
open Pool.P0001 Pool.P0050 Pool.P0194 Pool.P0201 Pool.P0201.Tests
namespace Pool.P0206.Tests
/-- P0194's kind weights of the instance as an `ENNReal` function. -/
noncomputable def wKE (lam : ℝ) (κ : Kd (par lam)) : ENNReal := ENNReal.ofReal (wK (par lam) κ)
theorem wK_nonneg (lam : ℝ) (κ : Kd (par lam)) : 0 ≤ wK (par lam) κ := by
  rcases κ with _ | _ | s <;> simp [wK] <;> norm_num
theorem sum_wK (lam : ℝ) : ∑ κ : Kd (par lam), wK (par lam) κ = 1 := by
  rw [Fintype.sum_option, Fintype.sum_option]
  have : ∑ s : (Σ j : Fin (par lam).D, Fin ((par lam).sl j)), wK (par lam) (some (some s)) = 1 / 2 := by
    simp only [wK, Finset.sum_const, Finset.card_univ, Fintype.card_sigma, Fintype.card_fin, nsmul_eq_mul]
    simp [par]
  rw [this]; simp [wK]; norm_num
theorem sum_wKE (lam : ℝ) : ∑ κ, wKE lam κ = 1 := by
  unfold wKE
  rw [← ENNReal.ofReal_sum_of_nonneg (fun κ _ => wK_nonneg lam κ), sum_wK]; simp
/-- P0194's round-kind law of the instance. -/
noncomputable def klaw (lam : ℝ) : PMF (Kd (par lam)) := PMF.ofFintype (wKE lam) (sum_wKE lam)
noncomputable abbrev mq (lam : ℝ) : MPar 2 (Fin 1) where
  P := par lam
  kx _ := 2
  κl := klaw lam
  Lf := 0
  Ns := 2
  TT := 30
  TB := 10
  Tc := 10
  ps := 1 / 2
  q := 1 / 2
  hps := by norm_num
  hq := by norm_num
  fA := inferInstance
  nN := ⟨by norm_num⟩
/-- Non-vacuity: the instance is in P0201's intended regime for `9` process rounds. -/
theorem intended_instance (lam : ℝ) : (mq lam).Intended 9 where
  kx_pos _ := by norm_num
  kx_xr _ := by simp
  κl_eq κ := by
    simp only [klaw, PMF.ofFintype_apply, wKE]
    exact ENNReal.toReal_ofReal (wK_nonneg lam κ)
  hD := by norm_num
  hLv := by norm_num
  hlev _ _ := by norm_num
  hLf _ _ := le_rfl
  hTc := by norm_num
  hTB := by norm_num
  hTT _ := by norm_num
theorem fit_instance (lam : ℝ) (ℓ : LossSeq 2) (ω : ℕ → Yc (mq lam) × Zc (mq lam)) (v : ℕ) :
    (Pool.P0095.members (mq lam).P.D (mq lam).P.Lv (SPu (mq lam) ℓ ω v)).card ≤ (mq lam).Ns :=
  (Finset.card_le_univ _).trans (by simp)
/-- The correspondence on the instance: at every process round `u < 9`, the machine plays P0194's `play`. -/
theorem act_run_instance (lam : ℝ) (ℓ : LossSeq 2) (ω : ℕ → Yc (mq lam) × Zc (mq lam)) (u : ℕ) (hu : u < 9) :
    (mach (mq lam)).act (u + 1) ((mach (mq lam)).run ℓ ω (u + 1)) (ω (u + 1)).1 =
      play (mq lam).P (sh ℓ) (ωR (mq lam) ω) (ωsM (mq lam) ω) (φM (mq lam) ω) u :=
  act_run_of_intended (intended_instance lam) hu (fun v _ => fit_instance lam ℓ ω v)
/-- Negative control: P0201's original test instance (kind law concentrated on the slot) is not in the intended
regime, since its kind law gives BASE rounds weight `0`, not `wB = 1/4`. -/
theorem not_intended_mp (lam : ℝ) (T : ℕ) : ¬ (mp lam).Intended T := by
  intro h
  have h1 := h.κl_eq none
  simp [mp, wK, par] at h1
end Pool.P0206.Tests
