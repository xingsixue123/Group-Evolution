import Pool.P0217.Regret
import Pool.P0206.Tests

/-! # Tests: the regret bounds apply to P0206's intended two-copy instance `mq2` (horizon `9`). -/

open Finset Pool.P0001 Pool.P0050 Pool.P0194 Pool.P0201 Pool.P0206.Tests

namespace Pool.P0217.Tests

attribute [local instance] Pool.P0082.coinFintype

/-- The round kinds of `mq2` form a law (`wB = wE = 1/4`, two slots of weight `1/4`). -/
theorem isLaw2 (lam : ℝ) : (mq2 lam).P.IsLaw := by
  refine ⟨by norm_num, by norm_num, fun _ => by norm_num, ?_⟩
  have h := sum_wK2 lam
  rw [Pool.P0194.sum_wK] at h
  exact h

open Classical in
/-- Non-vacuity: all hypotheses of `regret_le_base` hold on `mq2`. -/
theorem regret_le_base_instance (lam : ℝ) (ℓ : LossSeq 2) (ω₀ : Yc (mq2 lam) × Zc (mq2 lam))
    (rc₀ : RC (mq2 lam).P) :
    ∃ i : Fin 2, regret (mach (mq2 lam)).toMachine ℓ (9 + 1) ≤
      1 + (9 : ℕ) * ∑ arr, Pool.P0048.wtv (Pool.P0091.pC (mq2 lam).ps (mq2 lam).q) arr * ovf (mq2 lam) 9 ℓ rc₀ arr +
        ((mq2 lam).P.wB + ∑ s : Σ j : Fin (mq2 lam).P.D, Fin ((mq2 lam).P.sl j), (mq2 lam).P.xr s.1) *
          regret (Pool.P0055.Sub (mq2 lam).P.AB.toMachine (mq2 lam).P.wB (isLaw2 lam).1
            (Pool.P0202.wB_le_one (mq2 lam).P (isLaw2 lam))) (Pool.P0206.sh ℓ) 9 +
        ∑ arr, Pool.P0048.wtv (Pool.P0091.pC (mq2 lam).ps (mq2 lam).q) arr *
          (algT (mq2 lam) 9 ℓ rc₀ i arr + slotT (mq2 lam) 9 ℓ rc₀ arr) :=
  regret_le_base (intended_instance2 lam) (isLaw2 lam) (by norm_num) ℓ ω₀ rc₀

/-- On `mq2` the BASE coefficient `wB + Σ_s x_s` is `3/4`. -/
theorem base_coef2 (lam : ℝ) :
    (mq2 lam).P.wB + ∑ s : Σ j : Fin (mq2 lam).P.D, Fin ((mq2 lam).P.sl j), (mq2 lam).P.xr s.1 = 3 / 4 := by
  rw [Pool.P0210.sum_slot_weights]; simp [par2]; norm_num

/-- `fitP_of_blocks`'s capacity hypothesis `Σ_j sl_j ≤ Ns` holds on `mq2` (two one-slot threads, `Ns = 2`). -/
theorem cap2 (lam : ℝ) : ∑ j, (mq2 lam).P.sl j ≤ (mq2 lam).Ns := by simp [par2]

end Pool.P0217.Tests
