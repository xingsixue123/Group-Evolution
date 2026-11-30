import Pool.P0210.Split
import Pool.P0194.Tests

/-! # Tests: the regret split applies to P0194's test instance (its round kinds form a law). -/

open Finset Pool.P0001 Pool.P0194

namespace Pool.P0210.Tests

attribute [local instance] Pool.P0050.CoinAlg.fS Pool.P0050.CoinAlg.fY Pool.P0050.CoinAlg.fZ

/-- Non-vacuity: the hypotheses of `regret_split` hold on P0194's test instance. -/
theorem regret_split_instance (ℓ : LossSeq 2) (ωs : Fin 1 → Bool)
    (φ : ℕ → ℕ → ℕ → Fin Pool.P0194.Tests.par.K → Fin 1 → Bool) (rc₀ : RC Pool.P0194.Tests.par) (T : ℕ) (i : Fin 2) :
    ∑ ω : Fin T → RC Pool.P0194.Tests.par, Pool.P0202.pw (wR Pool.P0194.Tests.par) ω *
        ∑ u ∈ range T, ((ℓ u (play Pool.P0194.Tests.par ℓ (extR Pool.P0194.Tests.par rc₀ ω) ωs φ u)).toNat : ℝ) -
      ∑ u ∈ range T, ((ℓ u i).toNat : ℝ) =
      ∑ u ∈ range T, ∑ ω' : Fin u → RC Pool.P0194.Tests.par, Pool.P0202.pw (wR Pool.P0194.Tests.par) ω' *
        (Pool.P0194.Tests.par.wB * (bPol Pool.P0194.Tests.par ℓ (extR Pool.P0194.Tests.par rc₀ ω') u - (ℓ u i).toNat) +
          Pool.P0194.Tests.par.wE *
            (aPol Pool.P0194.Tests.par ℓ ωs φ (extR Pool.P0194.Tests.par rc₀ ω') u - (ℓ u i).toNat) +
          ∑ s : Σ j : Fin Pool.P0194.Tests.par.D, Fin (Pool.P0194.Tests.par.sl j), Pool.P0194.Tests.par.xr s.1 *
            (slotVal Pool.P0194.Tests.par ℓ ωs φ (extR Pool.P0194.Tests.par rc₀ ω') u s - (ℓ u i).toNat)) :=
  regret_split _ ℓ ωs φ Pool.P0194.Tests.par_intended.1 (by norm_num) rc₀ T i

/-- At horizon `0` both sides are `0` (sanity: the empty sum over rounds). -/
theorem expect_loss_zero (ℓ : LossSeq 2) (ωs : Fin 1 → Bool)
    (φ : ℕ → ℕ → ℕ → Fin Pool.P0194.Tests.par.K → Fin 1 → Bool) (rc₀ : RC Pool.P0194.Tests.par) :
    ∑ ω : Fin 0 → RC Pool.P0194.Tests.par, Pool.P0202.pw (wR Pool.P0194.Tests.par) ω *
        ∑ u ∈ range 0, ((ℓ u (play Pool.P0194.Tests.par ℓ (extR Pool.P0194.Tests.par rc₀ ω) ωs φ u)).toNat : ℝ) = 0 := by
  simp

/-- Losses for the computed instance: arm `1` (BASE's arm) loses, arm `0` (the copy's arm) does not. -/
def ℓg : LossSeq 2 := fun _ a => decide (a = 1)

open Pool.P0194.Tests in
/-- At round 0 copy 0 occupies the slot (it is sampled and not retired). -/
theorem occ0 (ω : ℕ → RC par) (φ : ℕ → ℕ → ℕ → Fin par.K → Fin 1 → Bool) :
    occAtS par ℓg ω (fun _ => true) φ 0 ⟨0, 0⟩ = some 0 := by
  have hm := mem0 ℓg ω φ
  have haux : (pool par ℓg ω (fun _ => true) φ 0).aux = ∅ := rfl
  have hb : (0 : Fin 1) ∈ Pool.P0176.blockMem 1 (sp par ℓg ω (fun _ => true) φ 0) 0 := by
    simp only [Pool.P0095.members] at hm
    simpa [Pool.P0176.blockMem] using hm
  simp only [occAtS]
  simp only [par] at hb ⊢
  simp [hb, haux]

theorem bPol_g (ω : ℕ → RC Pool.P0194.Tests.par) : bPol Pool.P0194.Tests.par ℓg ω 0 = 1 := by
  simp [bPol, ℓg, Pool.P0194.Tests.cst]

theorem aPol_g (φ : ℕ → ℕ → ℕ → Fin Pool.P0194.Tests.par.K → Fin 1 → Bool) (ω : ℕ → RC Pool.P0194.Tests.par) :
    aPol Pool.P0194.Tests.par ℓg (fun _ => true) φ ω 0 = 1 := by
  simp [aPol, ℓg, Pool.P0194.Tests.cst]

theorem slotVal_g (φ : ℕ → ℕ → ℕ → Fin Pool.P0194.Tests.par.K → Fin 1 → Bool) (ω : ℕ → RC Pool.P0194.Tests.par)
    (s : Σ j : Fin Pool.P0194.Tests.par.D, Fin (Pool.P0194.Tests.par.sl j)) :
    slotVal Pool.P0194.Tests.par ℓg (fun _ => true) φ ω 0 s = 0 := by
  obtain ⟨j, k⟩ := s
  have hj : j = 0 := Subsingleton.elim _ _
  subst hj
  have hk : k = 0 := Subsingleton.elim _ _
  subst hk
  unfold slotVal
  rw [occ0]
  simp [ℓg]

/-- **Positive control (computed instance, `T = 1`).** On P0194's test instance with losses `ℓg` and comparator arm
`0`, the expected regret over one round is `1/2`, and `regret_split` evaluates it term by term: BASE's policy loss is
`1` (`wB·(1 − 0) = 1/4`), ALG's is `1` (it picks BASE's meta-arm; `wE·(1 − 0) = 1/4`), the slot's value is `0` (its
occupant plays arm `0`; `(1/2)·(0 − 0) = 0`). -/
theorem split_computed (φ : ℕ → ℕ → ℕ → Fin Pool.P0194.Tests.par.K → Fin 1 → Bool) (rc₀ : RC Pool.P0194.Tests.par) :
    ∑ ω : Fin 1 → RC Pool.P0194.Tests.par, Pool.P0202.pw (wR Pool.P0194.Tests.par) ω *
        ∑ u ∈ range 1, ((ℓg u (play Pool.P0194.Tests.par ℓg (extR Pool.P0194.Tests.par rc₀ ω) (fun _ => true) φ u)).toNat : ℝ) -
      ∑ u ∈ range 1, ((ℓg u 0).toNat : ℝ) = 1 / 2 := by
  rw [regret_split _ ℓg _ φ Pool.P0194.Tests.par_intended.1 (by norm_num) rc₀ 1 0]
  simp only [Finset.sum_range_one, bPol_g, aPol_g, slotVal_g]
  simp [Pool.P0202.pw, ℓg, Pool.P0194.Tests.par]
  norm_num

/-- P0194's test instance with `wB = 2`: the round weights are not a law (P0194's `not_law`). -/
noncomputable abbrev parBad : ParD 2 (Fin 1) := { Pool.P0194.Tests.par with wB := 2 }

/-- **Negative control (`IsLaw` cannot be dropped).** With `wB = 2`, `T = 1`, all losses `1`: every gap on the right
side of `regret_split` is `0`, but the left side is `Σ wR − 1 = 2 + 1/4 + 1/2 − 1 = 7/4`. So the identity fails. -/
theorem split_fails_without_law (φ : ℕ → ℕ → ℕ → Fin parBad.K → Fin 1 → Bool) (rc₀ : RC parBad) :
    ∑ ω : Fin 1 → RC parBad, Pool.P0202.pw (wR parBad) ω *
        ∑ u ∈ range 1, (((fun _ _ => true : LossSeq 2) u (play parBad (fun _ _ => true) (extR parBad rc₀ ω) (fun _ => true) φ u)).toNat : ℝ) -
      ∑ u ∈ range 1, (((fun _ _ => true : LossSeq 2) u 0).toNat : ℝ) = 7 / 4 ∧
    ∑ u ∈ range 1, ∑ ω' : Fin u → RC parBad, Pool.P0202.pw (wR parBad) ω' *
        (parBad.wB * (bPol parBad (fun _ _ => true) (extR parBad rc₀ ω') u - (((fun _ _ => true : LossSeq 2) u 0).toNat : ℝ)) +
          parBad.wE * (aPol parBad (fun _ _ => true) (fun _ => true) φ (extR parBad rc₀ ω') u - (((fun _ _ => true : LossSeq 2) u 0).toNat : ℝ)) +
          ∑ s : Σ j : Fin parBad.D, Fin (parBad.sl j), parBad.xr s.1 *
            (slotVal parBad (fun _ _ => true) (fun _ => true) φ (extR parBad rc₀ ω') u s - (((fun _ _ => true : LossSeq 2) u 0).toNat : ℝ))) = 0 := by
  constructor
  · have hsum : ∑ ω : Fin 1 → RC parBad, Pool.P0202.pw (wR parBad) ω = ∑ rc : RC parBad, wR parBad rc := by
      rw [← (Equiv.funUnique (Fin 1) (RC parBad)).symm.sum_comp]
      simp [Pool.P0202.pw]
    simp only [Bool.toNat_true, Nat.cast_one, Finset.sum_range_one, mul_one]
    rw [hsum]
    simp [wR, wK, Fintype.sum_prod_type, Fintype.sum_option, Pool.P0194.Tests.cst]
    norm_num
  · have hsv : ∀ (ω : ℕ → RC parBad) (s : Σ j : Fin parBad.D, Fin (parBad.sl j)),
        slotVal parBad (fun _ _ => true) (fun _ => true) φ ω 0 s = 1 := by
      intro ω s
      unfold slotVal
      split <;> simp [bPol, Pool.P0194.Tests.cst]
    simp only [Finset.sum_range_one, hsv]
    simp [bPol, aPol, Pool.P0194.Tests.cst]

/-- The negative control as a failed identity: `regret_split`'s conclusion is false for `parBad` (`7/4 ≠ 0`). -/
theorem split_false_without_law (φ : ℕ → ℕ → ℕ → Fin parBad.K → Fin 1 → Bool) (rc₀ : RC parBad) :
    ∑ ω : Fin 1 → RC parBad, Pool.P0202.pw (wR parBad) ω *
        ∑ u ∈ range 1, (((fun _ _ => true : LossSeq 2) u (play parBad (fun _ _ => true) (extR parBad rc₀ ω) (fun _ => true) φ u)).toNat : ℝ) -
      ∑ u ∈ range 1, (((fun _ _ => true : LossSeq 2) u 0).toNat : ℝ) ≠
    ∑ u ∈ range 1, ∑ ω' : Fin u → RC parBad, Pool.P0202.pw (wR parBad) ω' *
        (parBad.wB * (bPol parBad (fun _ _ => true) (extR parBad rc₀ ω') u - (((fun _ _ => true : LossSeq 2) u 0).toNat : ℝ)) +
          parBad.wE * (aPol parBad (fun _ _ => true) (fun _ => true) φ (extR parBad rc₀ ω') u - (((fun _ _ => true : LossSeq 2) u 0).toNat : ℝ)) +
          ∑ s : Σ j : Fin parBad.D, Fin (parBad.sl j), parBad.xr s.1 *
            (slotVal parBad (fun _ _ => true) (fun _ => true) φ (extR parBad rc₀ ω') u s - (((fun _ _ => true : LossSeq 2) u 0).toNat : ℝ))) := by
  obtain ⟨h1, h2⟩ := split_fails_without_law φ rc₀
  rw [h1, h2]; norm_num

end Pool.P0210.Tests
