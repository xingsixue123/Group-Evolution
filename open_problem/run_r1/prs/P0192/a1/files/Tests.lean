import Pool.P0192.Proc181
import Pool.P0181.Tests

/-!
# Tests for the C2 bridge

* `γB_half` (positive control): two positions, one BASE position: `γB = 1/2`.
* `γB_zero` (negative control): no BASE position: `γB = 0`, so the hypothesis `hB` of the C2 bound is needed.
* `bound_instance` (satisfiability): every hypothesis of `sum_expect_bPol_sub_le_fixed'` is met on P0181's one-position
  BASE instance with its constant BASE (`ρ = H`, P0001's `regret_le`).
* `expect_bPol_cst` (positive control, exact value): on that instance the expected BASE policy loss at round `t` equals
  the loss of arm `1` at `t`, and `expect_bPol_eq_expLoss` identifies it with `Sub`'s expected loss.
-/

open Finset Pool.P0001 Pool.P0050 Pool.P0181 Pool.P0192 Pool.P0192

namespace Pool.P0192.Tests

/-- Two positions: position `0` is a BASE position, position `1` an exploitation position. -/
noncomputable abbrev par2 (bs : Bool) : Par 2 (Fin 1) where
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
  isBase y := bs && decide (y = 0)
  cB := 2
  Bmin := 1
  Λ _ _ := 0
  AB := Pool.P0181.Tests.cst
  σA := Unit
  sA0 := ()
  draw _ _ _ := none
  updA _ _ _ _ _ := ()
  occ_slot _ _ _ h := by simp at h
  occ_mem _ _ _ h := by simp at h
  slot_base _ h := by simp at h
  draw_mem _ _ _ _ h := by simp at h

theorem γB_half : γB (par2 true) = 1 / 2 := by
  unfold γB
  have : (univ.filter fun y => (par2 true).isBase y = true).card = 1 := by decide
  rw [this]
  norm_num

theorem γB_zero : γB (par2 false) = 0 := by
  unfold γB
  simp

theorem cst_hom : Pool.P0173.CoinHom Pool.P0181.Tests.cst := ⟨fun _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩

/-- All hypotheses of the C2 bound hold on P0181's one-position BASE instance (with `ν` any law with weights `wR`). -/
theorem bound_instance (ν : PMF (RC (Pool.P0181.Tests.par false true (by simp))))
    (hν : ∀ rc, (ν rc).toReal = wR (Pool.P0181.Tests.par false true (by simp)) rc) (ℓ : LossSeq 2) (T H : ℕ)
    (E : (t : ℕ) → (Fin t → RC (Pool.P0181.Tests.par false true (by simp))) → ℕ →
      RC (Pool.P0181.Tests.par false true (by simp)))
    (hE : ∀ t ω' v (hv : v < t), E t ω' v = ω' ⟨v, hv⟩) (i : Fin 2) :
    ∑ t ∈ Finset.range T, Pool.P0129.expect ν t
        (fun ω' => bPol (Pool.P0181.Tests.par false true (by simp)) ℓ (E t ω') t - ((ℓ t i).toNat : ℝ)) ≤
      (1 / γB (Pool.P0181.Tests.par false true (by simp))) *
        (H + T * ((1 + γB (Pool.P0181.Tests.par false true (by simp))) ^ T / 2 ^ (H + 1))) :=
  sum_expect_bPol_sub_le_fixed' _ (by simp) (by simp) (by decide) cst_hom ν hν ℓ T H H (by positivity)
    (fun ℓ' m _ hm => (regret_le _ ℓ' m).trans (by exact_mod_cast hm)) E hE i

/-- On the constant BASE, BASE's policy loss is the loss of arm `1`, and so is `Sub`'s expected loss. -/
theorem expect_bPol_cst (ℓ : LossSeq 2) (t : ℕ)
    (E : (Fin t → RC (Pool.P0181.Tests.par false true (by simp))) → ℕ →
      RC (Pool.P0181.Tests.par false true (by simp)))
    (hE : ∀ ω' v (hv : v < t), E ω' v = ω' ⟨v, hv⟩) :
    (Pool.P0055.Sub Pool.P0181.Tests.cst.toMachine (γB (Pool.P0181.Tests.par false true (by simp)))
        (γB_nonneg _) (γB_le_one _)).expLoss ℓ t = ((ℓ t 1).toNat : ℝ) := by
  rw [← expect_bPol_eq_expLoss (Pool.P0181.Tests.par false true (by simp)) (by simp) (by simp)
    (w0 := wR _) (fun _ => rfl) ℓ t E hE]
  have hb : ∀ ω', bPol (Pool.P0181.Tests.par false true (by simp)) ℓ (E ω') t = ((ℓ t 1).toNat : ℝ) := by
    intro ω'; simp [bPol]
  simp only [hb, ← Finset.sum_mul]
  rw [sum_pw_one (prodLaw_wR _ (by simp) (by simp)).sum_one, one_mul]

end Pool.P0192.Tests
