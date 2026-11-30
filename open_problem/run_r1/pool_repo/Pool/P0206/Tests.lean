import Pool.P0206.Correspondence
import Pool.P0201.Tests
import Pool.P0199.Tests
/-!
# Tests for the correspondence
A two-copy, two-thread instance with merges at every round and P0194's kind weights (`wB = wE = 1/4`, slot weights
`1/4`), caps for `9` process rounds: `MPar.Intended` holds (non-vacuity), every start pool fits, and `run_inv_of_intended`
/ `act_run_of_intended` give the invariant and the machine's arm at every process round `u < 9`. Negative control:
P0201's original instance (kind law concentrated on the slot) is NOT in the intended regime. -/
open Pool.P0001 Pool.P0050 Pool.P0194 Pool.P0201 Pool.P0201.Tests
namespace Pool.P0206.Tests
/-! ### A two-copy, two-thread instance with merges at every round -/
/-- Two copies (copy `c` plays arm `c` and enters at process round `c`), two threads with one slot each (weight `1/4`
each; each slot holds copy `0` if it is in the thread's block, else copy `1`), epochs of length `1` (merges at the end
of every round), a two-state BASE, ALG draws copy `1` when active and stores the last bit; `wB = wE = 1/4`. -/
noncomputable abbrev par2 (lam : ℝ) : ParD 2 (Fin 2) where
  E c := c
  thr0 _ := 0
  θ := 0
  R := 1
  K := 1
  D := 2
  Lv := 2
  Bt _ := 1
  lev _ _ := 0
  sl _ := 1
  xr _ := 1 / 4
  lay _ V _ := if (0 : Fin 2) ∈ V then some 0 else if (1 : Fin 2) ∈ V then some 1 else none
  arm c := c
  wB := 1 / 4
  wE := 1 / 4
  cB := 4
  Bmin := 1
  Λ _ _ := lam
  AB := Pool.P0199.Tests.bit
  N := 1
  σA := Bool
  sA0 := false
  draw _ V _ := if (1 : Fin 2) ∈ V then some 1 else none
  updA _ _ _ _ b := b
  lay_mem _ V _ x h := by split_ifs at h <;> simp_all
  draw_mem _ V _ x h := by split_ifs at h <;> simp_all
theorem wK2_nonneg (lam : ℝ) (κ : Kd (par2 lam)) : 0 ≤ wK (par2 lam) κ := by
  rcases κ with _ | _ | s <;> simp [wK] <;> norm_num
theorem sum_wK2 (lam : ℝ) : ∑ κ : Kd (par2 lam), wK (par2 lam) κ = 1 := by
  rw [Fintype.sum_option, Fintype.sum_option]
  have : ∑ s : (Σ j : Fin (par2 lam).D, Fin ((par2 lam).sl j)), wK (par2 lam) (some (some s)) = 1 / 2 := by
    simp only [wK, Finset.sum_const, Finset.card_univ, Fintype.card_sigma, Fintype.card_fin, nsmul_eq_mul]
    simp [par2]; norm_num
  rw [this]; simp [wK]; norm_num
theorem sum_wKE2 (lam : ℝ) : ∑ κ, ENNReal.ofReal (wK (par2 lam) κ) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg (fun κ _ => wK2_nonneg lam κ), sum_wK2]; simp
/-- P0194's round-kind law of the two-copy instance. -/
noncomputable def klaw2 (lam : ℝ) : PMF (Kd (par2 lam)) :=
  PMF.ofFintype (fun κ => ENNReal.ofReal (wK (par2 lam) κ)) (sum_wKE2 lam)
noncomputable abbrev mq2 (lam : ℝ) : MPar 2 (Fin 2) :=
  { P := par2 lam, kx := fun _ => 4, κl := klaw2 lam, Lf := 0, Ns := 2, TT := 50, TB := 10, Tc := 10,
    ps := 1 / 2, q := 1 / 2, hps := by norm_num, hq := by norm_num, fA := inferInstance, nN := ⟨by norm_num⟩ }
theorem intended_instance2 (lam : ℝ) : (mq2 lam).Intended 9 where
  kx_pos _ := by norm_num
  kx_xr _ := by simp
  κl_eq κ := by
    simp only [klaw2, PMF.ofFintype_apply]
    exact ENNReal.toReal_ofReal (wK2_nonneg lam κ)
  hD := by norm_num
  hLv := by norm_num
  hlev _ _ := by norm_num
  hLf _ _ := le_rfl
  hTc := by norm_num
  hTB := by norm_num
  hTT _ := by norm_num
theorem merge_every_round2 (lam : ℝ) (r u : ℕ) : (mq2 lam).P.Bt r ∣ u + 1 := one_dvd _
theorem entries_differ2 (lam : ℝ) : (mq2 lam).P.E 0 ≠ (mq2 lam).P.E 1 := by simp
theorem fit_instance2 (lam : ℝ) (ℓ : LossSeq 2) (ω : ℕ → Yc (mq2 lam) × Zc (mq2 lam)) (v : ℕ) :
    (Pool.P0095.members (mq2 lam).P.D (mq2 lam).P.Lv (SPu (mq2 lam) ℓ ω v)).card ≤ (mq2 lam).Ns :=
  (Finset.card_le_univ _).trans (by simp)
/-- The full invariant on the two-copy instance (start pools of both copies, the table between them, retirement
flags, BASE counts at entry, BASE's two-valued state and count, ALG's state), for every loss sequence, coin path and
`u < 9`. -/
theorem run_inv_instance2 (lam : ℝ) (ℓ : LossSeq 2) (ω : ℕ → Yc (mq2 lam) × Zc (mq2 lam)) (u : ℕ) (hu : u < 9) :
    Inv ℓ ω u ((mach (mq2 lam)).run ℓ ω (u + 1)) :=
  run_inv_of_intended (intended_instance2 lam) hu (fun v _ => fit_instance2 lam ℓ ω v)
theorem act_run_instance2 (lam : ℝ) (ℓ : LossSeq 2) (ω : ℕ → Yc (mq2 lam) × Zc (mq2 lam)) (u : ℕ) (hu : u < 9) :
    (mach (mq2 lam)).act (u + 1) ((mach (mq2 lam)).run ℓ ω (u + 1)) (ω (u + 1)).1 =
      play (mq2 lam).P (sh ℓ) (ωR (mq2 lam) ω) (ωsM (mq2 lam) ω) (φM (mq2 lam) ω) u :=
  act_run_of_intended (intended_instance2 lam) hu (fun v _ => fit_instance2 lam ℓ ω v)
/-- Negative control: P0201's original test instance (kind law concentrated on the slot) is not in the intended
regime, since its kind law gives BASE rounds weight `0`, not `wB = 1/4`. -/
theorem not_intended_mp (lam : ℝ) (T : ℕ) : ¬ (mp lam).Intended T := by
  intro h
  have h1 := h.κl_eq none
  simp [mp, wK, par] at h1
end Pool.P0206.Tests
