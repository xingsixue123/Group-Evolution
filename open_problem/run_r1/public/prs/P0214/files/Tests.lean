import Pool.P0214.CoinLaw
import Pool.P0206.Tests
import Pool.P0202.SubBridge

/-! # Tests: the coin-law bound applies to P0206's intended two-copy instance `mq2` (horizon `9`). -/

open Finset Pool.P0001 Pool.P0050 Pool.P0194 Pool.P0201 Pool.P0206.Tests

namespace Pool.P0214.Tests

attribute [local instance] finSeqYZ finSeqJ Pool.P0082.coinFintype

open Classical in
/-- Non-vacuity: the hypotheses of `sum_expLoss_le_intended` hold on `mq2` (P0206's `intended_instance2`). -/
theorem bound_instance (lam : ℝ) (ℓ : LossSeq 2) (ω₀ : Yc (mq2 lam) × Zc (mq2 lam)) (rc₀ : RC (mq2 lam).P) :
    ∑ t ∈ range (9 + 1), (mach (mq2 lam)).toMachine.expLoss ℓ t ≤
      ∑ arr : Pool.P0116.Arr (pp (mq2 lam)) 9 → Bool,
        Pool.P0048.wtv (Pool.P0091.pC (mq2 lam).ps (mq2 lam).q) arr *
        ∑ rc : Fin 9 → RC (mq2 lam).P, (∏ u, wR (mq2 lam).P (rc u)) * Hf (mq2 lam) 9 ℓ rc₀ rc arr :=
  sum_expLoss_le_intended (intended_instance2 lam) ℓ ω₀ rc₀

/-- The machine's round-coin weights are P0194's on the instance. -/
theorem weights_instance (lam : ℝ) (rc : RC (mq2 lam).P) : wK' (mq2 lam) rc = wR (mq2 lam).P rc :=
  wK'_eq_wR (intended_instance2 lam).κl_eq rc

open Classical in
/-- The bound's integrand is at least the dummy round's `1` (a sanity floor: it is not a trivially small quantity). -/
theorem Hf_ge_one (lam : ℝ) (ℓ : LossSeq 2) (rc₀ : RC (mq2 lam).P) (rc : Fin 9 → RC (mq2 lam).P)
    (arr : Pool.P0116.Arr (pp (mq2 lam)) 9 → Bool) : 1 ≤ Hf (mq2 lam) 9 ℓ rc₀ rc arr := by
  unfold Hf
  have h1 : (0 : ℝ) ≤ ∑ u ∈ range 9, ((Pool.P0206.sh ℓ u (play (mq2 lam).P (Pool.P0206.sh ℓ)
      (extRC (mq2 lam) 9 rc₀ rc) (Pool.P0082.ωsC (mq2 lam).P.E 9 (mq2 lam).P.D (mq2 lam).Lf (mq2 lam).P.K arr)
      (Pool.P0082.φC 9 (mq2 lam).P.D (mq2 lam).Lf (mq2 lam).P.K arr) u)).toNat : ℝ) :=
    Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have h2 : (0 : ℝ) ≤ (9 : ℕ) * (if FitP (mq2 lam) 9 ℓ rc₀ rc arr then 0 else 1) := by
    split_ifs <;> norm_num
  linarith

end Pool.P0214.Tests

namespace Pool.P0214.Tests2

open Finset Pool.P0001 Pool.P0050 Pool.P0194 Pool.P0201 Pool.P0206.Tests Pool.P0214

attribute [local instance] finSeqYZ finSeqJ Pool.P0082.coinFintype

/-- All-zero losses. -/
def zl : LossSeq 2 := fun _ _ => false

theorem isLaw2 (lam : ℝ) : (par2 lam).IsLaw := by
  refine ⟨by norm_num, by norm_num, fun _ => by norm_num, ?_⟩
  simp; norm_num

open Classical in
/-- **Positive control (the bound is informative).** With zero losses on `mq2` (where every start pool fits, `Ns = 2 =
|ι|`), the integrand is `1`, so the right-hand side of `sum_expLoss_le_intended` equals `1`, far below the trivial
`T + 1 = 10`. -/
theorem rhs_zero_loss (lam : ℝ) (rc₀ : RC (mq2 lam).P) :
    ∑ arr : Pool.P0116.Arr (pp (mq2 lam)) 9 → Bool,
        Pool.P0048.wtv (Pool.P0091.pC (mq2 lam).ps (mq2 lam).q) arr *
        ∑ rc : Fin 9 → RC (mq2 lam).P, (∏ u, wR (mq2 lam).P (rc u)) * Hf (mq2 lam) 9 zl rc₀ rc arr = 1 := by
  have hfit : ∀ rc arr, FitP (mq2 lam) 9 zl rc₀ rc arr := fun _ _ _ _ =>
    (Finset.card_le_univ _).trans (by simp)
  have hHf : ∀ rc arr, Hf (mq2 lam) 9 zl rc₀ rc arr = 1 := by
    intro rc arr
    simp [Hf, hfit rc arr, zl, Pool.P0206.sh]
  have h1 : ∑ rc, wR (mq2 lam).P rc = 1 := sum_wR _ (isLaw2 lam) (by norm_num)
  have hpw : ∑ rc : Fin 9 → RC (mq2 lam).P, (∏ u, wR (mq2 lam).P (rc u)) = 1 :=
    Pool.P0202.sum_pw_one h1 9
  simp only [hHf, mul_one, hpw]
  exact Pool.P0048.sum_wtv _

/-- The instance with no room for members (`Ns = 0`): still in the intended regime (it does not constrain `Ns`). -/
noncomputable abbrev mq0 (lam : ℝ) : MPar 2 (Fin 2) := { mq2 lam with Ns := 0 }

theorem intended_mq0 (lam : ℝ) : (mq0 lam).Intended 9 where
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

/-- **Overflow is exercised.** On `mq0`, when the array samples every copy (in particular copy `0`, entering at round
`0`), copy `0` is a start-pool member at round `0`, so `FitP` fails and the integrand carries the overflow term `T = 9`. -/
theorem overflow_exercised (lam : ℝ) (ℓ : LossSeq 2) (rc₀ : RC (mq0 lam).P) (rc : Fin 9 → RC (mq0 lam).P) :
    ¬ FitP (mq0 lam) 9 ℓ rc₀ rc (fun _ => true) ∧ 9 + 1 ≤ Hf (mq0 lam) 9 ℓ rc₀ rc (fun _ => true) := by
  have hmem : (0 : Fin 2) ∈ Pool.P0095.members (mq0 lam).P.D (mq0 lam).P.Lv
      (sp (mq0 lam).P (Pool.P0206.sh ℓ) (extRC (mq0 lam) 9 rc₀ rc)
        (Pool.P0082.ωsC (mq0 lam).P.E 9 (mq0 lam).P.D (mq0 lam).Lf (mq0 lam).P.K (fun _ => true))
        (Pool.P0082.φC 9 (mq0 lam).P.D (mq0 lam).Lf (mq0 lam).P.K (fun _ => true)) 0) := by
    simp [sp, pool, Pool.P0176.dzRun, Pool.P0156.gRun, Pool.P0065.startPools, Pool.P0065.sample,
      Pool.P0065.inherit, Pool.P0065.newAtT, Pool.P0095.members, Pool.P0082.ωsC]
    exact ⟨0, by norm_num, 0, by norm_num, by simp⟩
  have hnot : ¬ FitP (mq0 lam) 9 ℓ rc₀ rc (fun _ => true) := by
    intro h
    have := h 0 (by norm_num)
    exact absurd (Nat.le_zero.1 this) (Finset.card_pos.2 ⟨_, hmem⟩).ne'
  refine ⟨hnot, ?_⟩
  unfold Hf
  rw [if_neg hnot]
  have key : ∀ S : ℝ, 0 ≤ S → (9 : ℝ) + 1 ≤ 1 + S + ((9 : ℕ) : ℝ) * 1 := fun S hS => by norm_num; linarith
  exact key _ (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)

end Pool.P0214.Tests2
