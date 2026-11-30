import Pool.P0202.Proc194
import Pool.P0194.Tests

/-!
# Tests for the C2 bridge on P0194's process

* `prodLaw_test` (satisfiability): P0194's test instance (`wB = 1/4`, a law of kinds) satisfies `ProdLaw` with `γ = 1/4`.
* `bound_instance` (satisfiability): every hypothesis of `sum_expect_bPol_sub_le_fixed` holds on that instance with its
  constant BASE (`ρ = H` via P0001's `regret_le`).
* `expLoss_cst` (exact value): `expect_bPol_eq_expLoss` gives the expected loss of `Sub (cst) (1/4)` at round `t` as
  `ℓ_t(1)` (a degenerate BASE whose policy ignores its state).
* `nu_exists`: the coin law `ν` assumed by `bound_instance` exists.
* `expLoss_switch` (non-degenerate positive control): a two-state BASE that switches arm after an update observing
  loss 1; the bridge gives `Sub`'s expected loss at round 1 as `1/4·ℓ_1(if ℓ_0(0) then 1 else 0) + 3/4·ℓ_1(0)`, the
  hand-computed value.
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
  sum_expect_bPol_sub_le_fixed par par_intended.1 par_intended.2.2.2 (by decide) (by norm_num) ν hν ℓ T H H
    (by positivity)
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

/-- The coin law required by `bound_instance` exists (P0194's `wR` is a law on the test instance). -/
theorem nu_exists : ∃ ν : PMF (RC par), ∀ rc, (ν rc).toReal = wR par rc :=
  exists_nu par par_intended.1 (by decide)

/-! ### A state-dependent BASE (non-degenerate positive control)

`sw` starts on arm `0` and moves to arm `1` for good once it is UPDATED after observing loss `1`. In P0194's process
BASE is updated only on BASE rounds (probability `wB = 1/4`), so by hand: BASE's policy loss at round `1` is
`ℓ_1(1)` if round `0` was a BASE round and `ℓ_0(0) = 1`, else `ℓ_1(0)`; its expectation is
`1/4·ℓ_1(if ℓ_0(0) then 1 else 0) + 3/4·ℓ_1(0)`. `expLoss_switch` derives this value for P0055's
`Sub (sw.toMachine) (1/4)` through the bridge. -/

/-- Two-state BASE: state `true` = switched to arm `1`. -/
noncomputable abbrev sw : CoinAlg 2 where
  S := Bool
  Y := Unit
  Z := Unit
  μ := PMF.pure ()
  ν := PMF.pure ()
  s0 := false
  act _ s _ := if s then 1 else 0
  upd _ s _ b _ := s || b

/-- P0194's test instance with the switching BASE. -/
noncomputable abbrev parS : ParD 2 (Fin 1) := { par with AB := sw }

theorem parS_law : parS.IsLaw := ⟨by norm_num, by norm_num, fun _ => by norm_num, by simp; norm_num⟩

theorem expLoss_switch (ℓ : LossSeq 2) :
    (Pool.P0055.Sub sw.toMachine parS.wB parS_law.1 (wB_le_one parS parS_law)).expLoss ℓ 1 =
      1 / 4 * ((ℓ 1 (if ℓ 0 0 then 1 else 0)).toNat : ℝ) + 3 / 4 * ((ℓ 1 0).toNat : ℝ) := by
  rw [expLoss_Sub_eq_coins (wR parS) ℓ parS_law.1 (wB_le_one parS parS_law) (prodLaw_wR parS parS_law (by decide)) 1]
  rw [show (Finset.univ : Finset (Fin 1 → RC parS)) = Finset.univ from rfl]
  rw [sum_snoc_pw (t := 0), Fintype.sum_unique]
  simp only [pw, Finset.univ_eq_empty, Finset.prod_empty, one_mul]
  have hrun : ∀ (ω0 : Fin 0 → RC parS) (w : RC parS),
      baseRun sw ℓ (fun rc => isB parS rc.1) (fun rc => rc.2.2.1) (fun rc => rc.2.2.2) 1 (Fin.snoc ω0 w) =
        (isB parS w.1 && ℓ 0 0) := by
    intro ω0 w
    simp only [baseRun, Fin.snoc_last]
    cases isB parS w.1 <;> simp
  simp only [hrun]
  rw [prodLaw_wR parS parS_law (by decide)
    (fun f _ _ => pol sw ℓ 1 (f && ℓ 0 0))]
  simp [pol, PMF.pure_apply]
  left; norm_num

end Pool.P0202.Tests
