import Pool.P0219.CheckD
import Pool.P0203.Tests

/-! Tests for P0219 on P0203's test instance `parL` (one copy, `Lv = 2`). -/

open Finset Pool.P0001 Pool.P0050 Pool.P0194 Pool.P0203 Pool.P0203.Tests

namespace Pool.P0219.Tests

/-- Positive control for `estGapD_eq`: at the entry round the estimated gap since entry is `0`. -/
theorem estGap_at_entry (ℓ : LossSeq 2) (φ : ℕ → ℕ → ℕ → Fin parL.K → Fin 1 → Bool) (ω : ℕ → RC parL) :
    Pool.P0211.estGapD parL ℓ (fun _ => true) φ ω 0 (parL.E 0) = 0 := by
  rw [estGapD_eq parL ℓ (fun _ => true) φ ω 0 (parL.E 0) le_rfl]
  ring

/-- `conc_good` instantiates on the test instance: on the two good events, the true gap of copy `0` since entry is
at most its estimated gap plus the two widths, at every `m ≤ T` up to which it is active and every thread fits. -/
theorem conc_good_instance (ℓ : LossSeq 2) (φ : ℕ → ℕ → ℕ → Fin parL.K → Fin 1 → Bool) (rc0 : RC parL)
    (ω : ℕ → RC parL) {L : ℝ} (T : ℕ)
    (hgS : Pool.P0158.GoodV (DS parL ℓ (fun _ => true) φ rc0 0) (gateS parL ℓ (fun _ => true) φ rc0 0)
      (rS parL 0) (Pool.P0158.rmax1 (rS parL 0)) L T (pre parL ω T))
    (hgB : Pool.P0158.GoodV (Pool.P0216.DB parL ℓ rc0) (fun _ _ => true) (fun _ => parL.cB)
      (Pool.P0158.rmax1 (fun _ => parL.cB)) L T (pre parL ω T))
    (m : ℕ) (hEm : parL.E 0 ≤ m) (hmT : m ≤ T)
    (hact : ∀ t, parL.E 0 ≤ t → t < m → (0 : Fin 1) ∈ active parL ℓ ω (fun _ => true) φ t)
    (hfit : ∀ t, parL.E 0 ≤ t → t < m → Pool.P0176.Fits parL.Lv parL.sl (sp parL ℓ ω (fun _ => true) φ t)) :
    ∑ t ∈ Ico (parL.E 0) m, (ℓr parL ℓ t 0 - bPol parL ℓ ω t) ≤
      Pool.P0211.estGapD parL ℓ (fun _ => true) φ ω 0 m
        + (Pool.P0158.widV (∑ s ∈ Ico (parL.E 0) m, rS parL 0 s) (Pool.P0158.rmax1 (rS parL 0) (parL.E 0) m) L
          + Pool.P0158.widV (∑ _s ∈ Ico (parL.E 0) m, parL.cB)
              (Pool.P0158.rmax1 (fun _ => parL.cB) (parL.E 0) m) L) :=
  conc_good parL ℓ (fun _ => true) φ rc0 ω T 0 hgS hgB m hEm hmT hact hfit

end Pool.P0219.Tests
