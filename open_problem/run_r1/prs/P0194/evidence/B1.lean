-- evidence: other Ev.condLoss_gt_one
import Pool.P0194.Tests

open Pool.P0001 Pool.P0050 Pool.P0194

noncomputable abbrev Ev.par2 : ParD 2 (Fin 1) :=
  { Pool.P0194.Tests.par with wB := 2 }

/-- With `wB = 2` (nothing in `ParD` forbids it) and all losses `1`, `condLoss` is `2 + 1/4 + 1/2 > 1`:
it is not an expected loss unless the round weights form a probability law. -/
theorem Ev.condLoss_gt_one (ω : ℕ → RC Ev.par2) (φ : ℕ → ℕ → ℕ → Fin Ev.par2.K → Fin 1 → Bool) :
    1 < condLoss Ev.par2 (fun _ _ => true) (fun _ => true) φ ω 0 := by
  rw [condLoss_eq Ev.par2 _ _ φ (by norm_num) ω 0]
  have hb : bPol Ev.par2 (fun _ _ => true) ω 0 = 1 := by
    simp [bPol, Pool.P0092.sum_toReal_one]
  have ha : aPol Ev.par2 (fun _ _ => true) (fun _ => true) φ ω 0 = 1 := by
    simp [aPol, Pool.P0092.sum_toReal_one]
  have hs : ∀ s, slotVal Ev.par2 (fun _ _ => true) (fun _ => true) φ ω 0 s = 1 := by
    intro s; unfold slotVal; split
    · simp
    · exact hb
  simp only [hb, ha, hs]
  norm_num
