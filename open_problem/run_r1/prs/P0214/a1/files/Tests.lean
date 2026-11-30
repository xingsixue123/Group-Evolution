import Pool.P0214.CoinLaw
import Pool.P0206.Tests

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
