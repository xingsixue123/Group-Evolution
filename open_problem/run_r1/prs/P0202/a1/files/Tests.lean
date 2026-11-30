import Pool.P0202.Proc194
import Pool.P0194.Tests

/-!
# Tests for the C2 bridge on P0194's process

* `prodLaw_test` (satisfiability): P0194's test instance (`wB = 1/4`, a law of kinds) satisfies `ProdLaw` with `γ = 1/4`.
* `bound_instance` (satisfiability): every hypothesis of `sum_expect_bPol_sub_le_fixed` holds on that instance with its
  constant BASE (`ρ = H` via P0001's `regret_le`).
* `expLoss_cst` (exact value): `expect_bPol_eq_expLoss` gives the expected loss of `Sub (cst) (1/4)` at round `t` as
  `ℓ_t(1)` (a degenerate BASE whose policy ignores its state).
* `not_prodLaw` (negative control): with the kind weights NOT a law (`wB = 2`), the weights do not sum to one, so
  `ProdLaw` fails for every `γ` (`ProdLaw.sum_one`): `IsLaw` cannot be dropped.
-/

open Finset Pool.P0001 Pool.P0050 Pool.P0194 Pool.P0202

namespace Pool.P0202.Tests

open Pool.P0194.Tests

theorem prodLaw_test :
    ProdLaw par.AB (wR par) (1 / 4) (fun rc => isB par rc.1) (fun rc => rc.2.2.1) (fun rc => rc.2.2.2) :=
  prodLaw_wR par par_intended.1 (by decide)

theorem bound_instance (ν : PMF (RC par)) (hν : ∀ rc, (ν rc).toReal = wR par rc) (ℓ : LossSeq 2) (T H : ℕ)
    (E : (t : ℕ) → (Fin t → RC par) → ℕ → RC par) (hE : ∀ t ω' v (hv : v < t), E t ω' v = ω' ⟨v, hv⟩)
    (i : Fin 2) :
    ∑ t ∈ Finset.range T, Pool.P0129.expect ν t (fun ω' => bPol par ℓ (E t ω') t - ((ℓ t i).toNat : ℝ)) ≤
      (1 / (1 / 4 : ℝ)) * (H + T * ((1 + 1 / 4) ^ T / 2 ^ (H + 1))) :=
  sum_expect_bPol_sub_le_fixed par par_intended (by decide) (by norm_num) ν hν ℓ T H H (by positivity)
    (fun ℓ' m _ hm => (regret_le _ ℓ' m).trans (by exact_mod_cast hm)) E hE i

theorem expLoss_cst (ℓ : LossSeq 2) (t : ℕ) (E : (Fin t → RC par) → ℕ → RC par)
    (hE : ∀ ω' v (hv : v < t), E ω' v = ω' ⟨v, hv⟩) :
    (Pool.P0055.Sub cst.toMachine par.wB par_intended.1.1 (wB_le_one par par_intended.1)).expLoss ℓ t =
      ((ℓ t 1).toNat : ℝ) := by
  rw [← expect_bPol_eq_expLoss par par_intended.1 (by decide) (w0 := wR par) (fun _ => rfl) ℓ t E hE]
  have hb : ∀ ω', bPol par ℓ (E ω') t = ((ℓ t 1).toNat : ℝ) := by
    intro ω'; simp [bPol]
  simp only [hb, ← Finset.sum_mul]
  rw [sum_pw_one (prodLaw_wR par par_intended.1 (by decide)).sum_one, one_mul]

/-- The kind weights with `wB = 2` (P0194's `not_law` instance). -/
noncomputable abbrev parBad : ParD 2 (Fin 1) := { par with wB := 2 }

theorem not_prodLaw (γ : ℝ) :
    ¬ ProdLaw parBad.AB (wR parBad) γ (fun rc => isB parBad rc.1) (fun rc => rc.2.2.1) (fun rc => rc.2.2.2) := by
  intro h
  have h1 := h.sum_one
  have hs : ∑ rc : RC parBad, wR parBad rc = 2 + 1 / 4 + 1 / 2 := by
    unfold wR
    simp only [Fintype.sum_prod_type]
    have : ∀ κ : Kd parBad, ∑ _d : Fin parBad.N, ∑ yB, ∑ zB,
        wK parBad κ * (1 / (parBad.N : ℝ)) * (parBad.AB.μ yB).toReal * (parBad.AB.ν zB).toReal = wK parBad κ := by
      intro κ
      simp [PMF.pure_apply]
    simp only [this, sum_wK]
    simp
  linarith

end Pool.P0202.Tests
