import Pool.P0064.QCoin

/-!
# Horizon padding for P0064 machines

* `runFin_congr`, `expLoss_congr`: the run and the expected loss of day `t` read only the losses of days `≤ t`.
* `pad`, **`regret_pad`**: the regret over `T` days equals the regret over `T' ≥ T` days on the sequence padded with
  zero losses after day `T`.
-/

open Finset Pool.P0001 Pool.P0015

namespace Pool.P0123

open scoped Pool.P0064

variable {n K : ℕ} (A : Pool.P0064.QCoinAlg n K)

/-- The realized run on day `t` reads only the losses of days `< t`. -/
theorem runFin_congr {ℓ ℓ' : LossSeq n} : ∀ t, (∀ s < t, ℓ s = ℓ' s) → ∀ ω : Fin t → A.Z,
    A.runFin ℓ t ω = A.runFin ℓ' t ω
  | 0, _, _ => rfl
  | t + 1, h, ω => by
    simp only [Pool.P0064.QCoinAlg.runFin]
    have ih := runFin_congr t (fun s hs => h s (by omega)) (Fin.init ω)
    rw [ih]
    have hb : A.bits ℓ t (A.runFin ℓ' t (Fin.init ω)) = A.bits ℓ' t (A.runFin ℓ' t (Fin.init ω)) := by
      unfold Pool.P0064.QCoinAlg.bits; rw [h t (by omega)]
    rw [hb]

/-- The expected loss of day `t` reads only the losses of days `≤ t`. -/
theorem expLoss_congr {ℓ ℓ' : LossSeq n} (t : ℕ) (h : ∀ s ≤ t, ℓ s = ℓ' s) :
    A.toQ.expLoss ℓ t = A.toQ.expLoss ℓ' t := by
  rw [Pool.P0064.expLoss_eq, Pool.P0064.expLoss_eq]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [runFin_congr A t (fun s hs => h s hs.le) ω, h t le_rfl]

/-- Zero-padding of a loss sequence after day `T`. -/
def pad (ℓ : LossSeq n) (T : ℕ) : LossSeq n := fun t i => if t < T then ℓ t i else false

/-- **Horizon padding**: the regret over `T` days equals the regret over `T' ≥ T` days on the sequence padded
with zero losses after day `T`. -/
theorem regret_pad (ℓ : LossSeq n) {T T' : ℕ} (hT : T ≤ T') :
    A.toQ.regret ℓ T = A.toQ.regret (pad ℓ T) T' := by
  unfold Pool.P0015.QMachine.regret
  have h1 : ∑ t ∈ range T', A.toQ.expLoss (pad ℓ T) t = ∑ t ∈ range T, A.toQ.expLoss ℓ t := by
    rw [← Finset.sum_range_add_sum_Ico _ hT]
    have h0 : ∑ t ∈ Ico T T', A.toQ.expLoss (pad ℓ T) t = 0 := by
      refine Finset.sum_eq_zero fun t ht => ?_
      rw [Finset.mem_Ico] at ht
      unfold Pool.P0015.QMachine.expLoss
      refine Finset.sum_eq_zero fun a _ => ?_
      simp [pad, show ¬ t < T by omega]
    rw [h0, add_zero]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [Finset.mem_range] at ht
    exact (expLoss_congr A t fun s hs => by funext i; simp [pad, show s < T by omega]).symm
  have h2 : bestLoss (pad ℓ T) T' = bestLoss ℓ T := by
    unfold bestLoss
    congr 1
    funext i
    unfold cumLoss
    rw [← Finset.sum_range_add_sum_Ico _ hT]
    have h0 : ∑ t ∈ Ico T T', (((pad ℓ T) t i).toNat : ℝ) = 0 :=
      Finset.sum_eq_zero fun t ht => by
        rw [Finset.mem_Ico] at ht; simp [pad, show ¬ t < T by omega]
    rw [h0, add_zero]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [Finset.mem_range] at ht
    simp [pad, ht]
  rw [h1, h2]

end Pool.P0123
