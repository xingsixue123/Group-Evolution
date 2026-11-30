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
    ∃ i : Fin 2, bestLoss ℓ (9 + 1) = cumLoss ℓ (9 + 1) i ∧ regret (mach (mq2 lam)).toMachine ℓ (9 + 1) ≤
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

/-- `fitP_of_blocks` applied on `mq2` at horizon `0` (the block hypothesis is vacuous there). -/
theorem fitP_mq2_zero (lam : ℝ) (ℓ : LossSeq 2) (rc₀ : RC (mq2 lam).P) (rc : Fin 0 → RC (mq2 lam).P)
    (arr : Pool.P0116.Arr (pp (mq2 lam)) 0 → Bool) : Pool.P0214.FitP (mq2 lam) 0 ℓ rc₀ rc arr :=
  fitP_of_blocks ℓ rc₀ rc arr (fun v hv => absurd hv (Nat.not_lt_zero v)) (cap2 lam)

/-- The block hypothesis of `fitP_of_blocks` is satisfiable at every horizon and on every run: it holds whenever every
thread has more slots than there are copies (`|ι| + 1 ≤ sl j`). So `fitP_of_blocks` applies on all runs of such
parameters with `Σ_j sl_j ≤ Ns`. -/
theorem blocks_of_many_slots {n : ℕ} {ι : Type} [Fintype ι] [LinearOrder ι] (m : MPar n ι)
    (hsl : ∀ j, Fintype.card ι + 1 ≤ m.P.sl j) {T : ℕ} (ℓ : LossSeq n) (rc₀ : RC m.P) (rc : Fin T → RC m.P)
    (arr : Pool.P0116.Arr (pp m) T → Bool) :
    ∀ v < T, ∀ j : Fin m.P.D, (Pool.P0176.blockMem m.P.Lv (sp m.P (Pool.P0206.sh ℓ) (Pool.P0214.extRC m T rc₀ rc)
      (Pool.P0082.ωsC m.P.E T m.P.D m.Lf m.P.K arr) (Pool.P0082.φC T m.P.D m.Lf m.P.K arr) v) j).card + 1 ≤
        m.P.sl j := fun _ _ j =>
  le_trans (Nat.add_le_add_right (Finset.card_le_univ _) 1) (hsl j)

/-- Hence, under those parameters, no start pool overflows on any run (`FitP`), at every horizon. -/
theorem fitP_of_many_slots {n : ℕ} {ι : Type} [Fintype ι] [LinearOrder ι] (m : MPar n ι)
    (hsl : ∀ j, Fintype.card ι + 1 ≤ m.P.sl j) (hN : ∑ j, m.P.sl j ≤ m.Ns) {T : ℕ} (ℓ : LossSeq n) (rc₀ : RC m.P)
    (rc : Fin T → RC m.P) (arr : Pool.P0116.Arr (pp m) T → Bool) : Pool.P0214.FitP m T ℓ rc₀ rc arr :=
  fitP_of_blocks ℓ rc₀ rc arr (blocks_of_many_slots m hsl ℓ rc₀ rc arr) hN

end Pool.P0217.Tests
