import Pool.P0189.BaseSub
import Pool.P0181.Tests

open Pool.P0001 Pool.P0050 Pool.P0181 Pool.P0189

/-!
# Tests for P0189

* `flip`/`parF`: a BASE that flips its state at each update (arm 0 in state `false`, arm 1 in `true`), two
  positions of which one is a BASE position (`qB_parF : qB = 1/2`).
* **`expLoss_flip`** (informative): `expLoss_eq` computes the subsampled machine's expected loss at round 1 as
  `ℓ_1(0)/2 + ℓ_1(1)/2` from the coin side (BASE has flipped iff round 0 was a BASE round).
* Negative control `qB_noBase`: with no BASE position `qB = 0`, so `base_term_le`'s hypothesis `0 < qB` fails.
* `base_term_flip`: `base_term_le` instantiated (joint satisfiability, `ρ = H` from the trivial regret bound).
-/

namespace Pool.P0189.Tests

/-- A BASE that pulls arm 0 in state `false`, arm 1 in state `true`, and flips its state at every update. -/
noncomputable abbrev flip : CoinAlg 2 where
  S := Bool
  Y := Unit
  Z := Unit
  μ := PMF.pure ()
  ν := PMF.pure ()
  s0 := false
  act _ s _ := if s then 1 else 0
  upd _ s _ _ _ := !s

/-- Two positions: position 0 is a BASE position, position 1 an exploitation position (so `qB = 1/2`). -/
noncomputable abbrev parF : Par 2 (Fin 1) where
  E _ := 0
  thr0 _ := 0
  θ := 0
  R := 1
  K := 1
  D := 1
  Lv := 1
  Bt _ := 1
  lev _ _ := 0
  S := 2
  N := 1
  occ _ _ := none
  arm _ := 0
  Lw _ _ := 0
  isSlot _ := false
  isBase y := decide (y = 0)
  cB := 2
  Bmin := 1
  Λ _ _ := 0
  AB := flip
  σA := Unit
  sA0 := ()
  draw _ _ _ := none
  updA _ _ _ _ _ := ()
  occ_slot _ _ _ h := by simp at h
  occ_mem _ _ _ h := by simp at h
  slot_base _ h := by simp at h
  draw_mem _ _ _ _ h := by simp at h

theorem qB_parF : qB parF = 1 / 2 := by
  unfold qB
  simp [Finset.filter_eq']

/-- Negative control: with no BASE position, `qB = 0`, so `base_term_le`'s hypothesis `0 < qB` fails (BASE would
never learn). -/
theorem qB_noBase : qB (Pool.P0181.Tests.par false false (by simp)) = 0 := by
  unfold qB; simp

/-- **Informative instance of `expLoss_eq`.** At round 1, BASE has flipped iff round 0 was a BASE round
(probability 1/2), so the subsampled machine's expected loss at round 1 is `ℓ_1(0)/2 + ℓ_1(1)/2`; the coin side is
computed directly. -/
theorem expLoss_flip (ℓ : LossSeq 2) (d : ℕ → RC parF) :
    (Pool.P0055.Sub (hom parF.AB).toMachine (qB parF) (qB_nonneg parF) (qB_le_one parF)).expLoss ℓ 1 =
      ((ℓ 1 0).toNat : ℝ) / 2 + ((ℓ 1 1).toNat : ℝ) / 2 := by
  rw [expLoss_eq parF ℓ (by norm_num) (by norm_num) d 1]
  rw [← (Equiv.funUnique (Fin 1) (RC parF)).symm.sum_comp]
  simp only [Fintype.sum_prod_type]
  simp [W, wR, bPol, sB, ext, Fin.sum_univ_two]
  ring

end Pool.P0189.Tests

namespace Pool.P0189.Tests

/-- `base_term_le` instantiated on `parF` (hypotheses jointly satisfiable: `ρ = H` from the trivial regret bound). -/
theorem base_term_flip (ℓ : LossSeq 2) (d : ℕ → RC parF) (T H : ℕ) :
    ∑ ω : Fin T → RC parF, W parF ω *
        ∑ u ∈ Finset.range T, (bPol parF ℓ (ext parF d ω) u - ((ℓ u 0).toNat : ℝ)) ≤
      (1 / qB parF) * ((H : ℝ) + T * ((1 + qB parF) ^ T / 2 ^ (H + 1))) :=
  base_term_le parF ℓ (by norm_num) (by norm_num) d (by rw [qB_parF]; norm_num) T H H (by positivity)
    (fun ℓ' m _ hm => (regret_le _ ℓ' m).trans (by exact_mod_cast hm)) 0

end Pool.P0189.Tests
