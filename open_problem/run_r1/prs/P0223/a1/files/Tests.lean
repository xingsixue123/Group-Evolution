import Pool.P0223.CreditD
import Pool.P0203.Tests

/-! Tests on P0203's test instance `parL` with a positive margin (`Λ = 1`). -/

open Finset Pool.P0001 Pool.P0050 Pool.P0194 Pool.P0203 Pool.P0203.Tests

namespace Pool.P0223.Tests

/-- `parL` with margin `Λ = 1` (P0194's test instance has `Λ = −1`, which `probe_pathD`'s `hΛ0` excludes). -/
noncomputable abbrev parΛ : ParD 2 (Fin 1) := { parL with Λ := fun _ _ => 1 }

theorem layOK_parΛ : Pool.P0191.LayOK parΛ.sl parΛ.lay := layOK_parL

/-- Negative control for `hΛ0`: P0194's own test instance has a negative margin. -/
theorem parL_margin_neg : ¬ ∀ x c, 0 ≤ parL.Λ x c := by
  intro h; have := h 0 0; norm_num [parL, Pool.P0194.Tests.par] at this

/-- **Non-vacuity of the parameter hypotheses**: `probe_credit_pathD` instantiates on `parΛ` (one copy, one thread,
rate `1/2`); only the run-dependent hypotheses (fits, good events, ALG's interval guarantees) remain. -/
theorem probe_credit_instance (ℓ : LossSeq 2) (φ : ℕ → ℕ → ℕ → Fin parΛ.K → Fin 1 → Bool) (rc0 : RC parΛ)
    (ω : ℕ → RC parΛ) (T : ℕ) (hT : 1 ≤ T) {L : ℝ} (hL : 0 < L)
    (hfit : ∀ t < T, Pool.P0176.Fits parΛ.Lv parΛ.sl (sp parΛ ℓ ω (fun _ => true) φ t))
    (hgS : ∀ x, Pool.P0158.GoodV (DS parΛ ℓ (fun _ => true) φ rc0 x) (gateS parΛ ℓ (fun _ => true) φ rc0 x)
      (rS parΛ x) (Pool.P0158.rmax1 (rS parΛ x)) L T (pre parΛ ω T))
    (hgB : Pool.P0158.GoodV (Pool.P0216.DB parΛ ℓ rc0) (fun _ _ => true) (fun _ => parΛ.cB)
      (Pool.P0158.rmax1 (fun _ => parΛ.cB)) L T (pre parΛ ω T))
    (r : Fin 1 → ℕ → ℝ)
    (hint : ∀ a b, a ≤ b → b ≤ T →
      -Pool.P0154.isum (fun u => bPol parΛ ℓ ω u - aPol parΛ ℓ (fun _ => true) φ ω u) a b ≤
        0 + Pool.P0154.isum (fun _ => (0 : ℝ)) a b + 0 * Real.sqrt ((b : ℝ) - a))
    (hA : ∀ x t, t ≤ T → parΛ.E x < t → (∀ u, parΛ.E x ≤ u → u < t → x ∈ active parΛ ℓ ω (fun _ => true) φ u) →
      Pool.P0154.isum (fun u => aPol parΛ ℓ (fun _ => true) φ ω u) (parΛ.E x) t ≤
        Pool.P0154.isum (fun u => ℓr parΛ ℓ u x) (parΛ.E x) t + r x t) :
    ∑ u ∈ range T, ∑ s : (Σ j : Fin parΛ.D, Fin (parΛ.sl j)),
        parΛ.xr s.1 * (slotVal parΛ ℓ (fun _ => true) φ ω u s - bPol parΛ ℓ ω u) ≤
      ∑ x ∈ univ.filter (fun x => parΛ.E x < T),
          Pool.P0209.rateD parΛ ℓ (fun _ => true) φ ω
              (Pool.P0223.bOf parΛ ℓ (fun _ => true) φ (by norm_num) (by norm_num) (fun _ _ => by norm_num) ω T x - 1) x *
            (Pool.P0223.MOfW parΛ L
              (Pool.P0223.bOf parΛ ℓ (fun _ => true) φ (by norm_num) (by norm_num) (fun _ _ => by norm_num) ω T x) x
              + parΛ.Bmin)
        + (((∑ j : Fin parΛ.D, (parΛ.sl j : ℝ)) * ∑ j : Fin parΛ.D, parΛ.xr j) *
          Pool.P0154.isum (fun u => bPol parΛ ℓ ω u - aPol parΛ ℓ (fun _ => true) φ ω u) 0 T
        + ∑ j : Fin parΛ.D, parΛ.xr j * ((∑ j : Fin parΛ.D, (parΛ.sl j : ℝ)) * 0 *
            (2 * (Pool.P0223.Wj parΛ ℓ (fun _ => true) φ (by norm_num) (by norm_num) (fun _ _ => by norm_num)
              ω T j).card + 1)
          + (∑ j : Fin parΛ.D, (parΛ.sl j : ℝ)) * Pool.P0154.isum (fun _ => (0 : ℝ)) 0 T
          + (∑ j : Fin parΛ.D, (parΛ.sl j : ℝ)) * 0 *
            (Real.sqrt T * Real.sqrt (2 * (Pool.P0223.Wj parΛ ℓ (fun _ => true) φ (by norm_num) (by norm_num)
              (fun _ _ => by norm_num) ω T j).card + 1))
          + ∑ i ∈ Pool.P0223.Wj parΛ ℓ (fun _ => true) φ (by norm_num) (by norm_num) (fun _ _ => by norm_num)
              ω T j, max 0 (r i.1 i.2))) :=
  Pool.P0223.probe_credit_pathD parΛ ℓ (fun _ => true) φ (by norm_num) (by norm_num) (fun _ _ => by norm_num)
    rc0 ω T hT hL (by norm_num) layOK_parΛ (fun _ => by norm_num) (fun i j _ => le_of_eq (by congr 1))
    (by norm_num) (fun _ _ => by norm_num) hfit hgS hgB (fun _ => 0) 0 0 (fun _ => le_rfl) le_rfl le_rfl hint r hA

end Pool.P0223.Tests
