import Pool.P0222.OccW
import Pool.P0208.Tests

/-! Tests for the occupancy width, on P0203's instance `parL` (one copy, one thread with one slot, `x = 1/2`). -/

open Finset Pool.P0001 Pool.P0194 Pool.P0203 Pool.P0203.Tests Pool.P0208 Pool.P0208.Tests Pool.P0222

namespace Pool.P0222.Tests

/-- The occupancy hypotheses hold on `parL` with `M = 2`, `ρ = 1`, `n = T = 1`, `Θ = 0`, `xmin = 1/2`. -/
theorem widV_occ_parL (s : ℕ) :
    Pool.P0158.widV (∑ u ∈ Ico s (s + 4), rS parL 0 u) (Pool.P0158.rmax1 (rS parL 0) s (s + 4)) 1 ≤
      Wocc 1 (1 / 2) 2 1 1 1 0 (s + 4 - s) :=
  widV_le_occ parL 0 (L := 1) (xmin := 1 / 2) (M := 2) (ρ := 1) (nn := 1) (TT := 1) (Θ := 0) (by norm_num)
    (by norm_num) (by norm_num) (fun _ => by show (1 / 2 : ℝ) ≤ 1 / 2; exact le_rfl) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (fun _ => by norm_num) (fun i _ => by norm_num)
    (by simp [Pool.P0191.xrN])
    (fun i hi => by
      have : ¬ i < parL.D := by show ¬ i < 1; omega
      simp [Pool.P0191.xrN, this])
    (by norm_num) (fun _ => by norm_num)

/-- Its value: `Wocc(4) = 4 + 2√8` here (the range part `2L/xmin = 4`, the variance part `2√(1·(4·2 + 0))`). -/
theorem Wocc_val : Wocc 1 (1 / 2) 2 1 1 1 0 4 = 4 + 2 * √8 := by
  unfold Wocc; norm_num

/-- **Negative control** for `Wocc_mono`'s hypothesis `0 ≤ M`: with `M = −1` and a positive occupancy part the width
decreases from length `0` to length `1`. -/
theorem not_mono_negM : ¬ Monotone (Wocc 1 1 (-1) 1 1 1 1) := by
  intro h
  have h01 := h (show (0 : ℕ) ≤ 1 by norm_num)
  unfold Wocc at h01
  norm_num at h01

/-- **Positive control for `hlo_occ`** on a nonempty interval: horizon `T = 1`, `L = 2`, the sampled copy active at
round `0`. -/
theorem hlo_occ_parL (ℓ : LossSeq 2) (ω : ℕ → RC parL) (φ : ℕ → ℕ → ℕ → Fin parL.K → Fin 1 → Bool) (rc0 : RC parL) :
    ∑ u ∈ Ico 0 1, ℓr parL ℓ u 0 ≤ ∑ u ∈ Ico 0 1, Pool.P0105.incrOf (dat parL ℓ ω (fun _ => true) φ) u 0 +
      Wocc 2 (1 / 2) 2 1 1 1 0 (1 - 0) :=
  hlo_occ parL ℓ ω (fun _ => true) φ (by norm_num) (by norm_num) (fun _ _ => by norm_num) rc0
    (L := 2) (xmin := 1 / 2) (M := 2) (ρ := 1) (nn := 1) (TT := 1) (Θ := 0)
    (by norm_num) (by norm_num) (by norm_num) (fun _ => by show (1 / 2 : ℝ) ≤ 1 / 2; exact le_rfl) (by norm_num)
    (by norm_num) (by norm_num)
    (by norm_num) (fun _ => by norm_num) (fun i _ => by norm_num) (by simp [Pool.P0191.xrN])
    (fun i hi => by
      have : ¬ i < parL.D := by show ¬ i < 1; omega
      simp [Pool.P0191.xrN, this])
    (fun _ => by norm_num) 1 (fun f => goodV_parL ℓ φ rc0 f 1 (by norm_num) _) (fun u _ => fits_parL _) 0
    (by norm_num) le_rfl
    ((presAct_iff_parL ℓ ω φ 0 1).2 fun u h1 h2 => by
      have : u = 0 := by omega
      subst this; exact active0 ℓ ω φ)

/-- **Positive control for `hup_occ`** (sampled branch, all hypotheses discharged): horizon `T = 1`, `L = 2`, record
`[0, 1)`. -/
theorem hup_occ_parL (ℓ : LossSeq 2) (ω : ℕ → RC parL) (φ : ℕ → ℕ → ℕ → Fin parL.K → Fin 1 → Bool)
    (rc0 : RC parL) :
    ∑ u ∈ Ico (parL.E 0) 1, Pool.P0105.incrOf (Pool.P0186.recD parL.E parL.thr0 parL.θ parL.R parL.K parL.D parL.Lv
      parL.Bt parL.lev
      (Pool.P0176.dzUpd parL.D parL.Lv parL.sl 1 1 parL.xr (ℓr parL ℓ) (rhD parL ℓ ω) parL.lay (zc parL ω)) ∅
      (fun c' => Pool.P0176.dzUpd parL.D parL.Lv parL.sl 1 1 parL.xr (ℓr parL ℓ) (rhD parL ℓ ω)
        (Pool.P0176.lastLay parL.sl c') (zc parL ω)) (fun _ => ∅) (fun _ => true) φ 0) u 0 ≤
      ∑ u ∈ Ico (parL.E 0) 1, ℓr parL ℓ u 0 + Wocc 2 (1 / 2) 2 1 1 1 0 (1 - parL.E 0) :=
  hup_occ parL ℓ ω (fun _ => true) φ (by norm_num) (by norm_num) (fun _ _ => by norm_num) rc0 0
    (L := 2) (xmin := 1 / 2) (M := 2) (ρ := 1) (nn := 1) (TT := 1) (Θ := 0)
    (by norm_num) (by norm_num) (by norm_num) (fun _ => by show (1 / 2 : ℝ) ≤ 1 / 2; exact le_rfl) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (fun _ => by norm_num) (fun i _ => by norm_num)
    (by simp [Pool.P0191.xrN])
    (fun i hi => by
      have : ¬ i < parL.D := by show ¬ i < 1; omega
      simp [Pool.P0191.xrN, this])
    (by norm_num) 1
    (fun _ => goodV_parL ℓ φ rc0 0 1 (by norm_num) _) (fun _ u _ => fits_parL _)
    (fun h => absurd h (by simp)) (fun h => absurd h (by simp)) 1 (by norm_num) le_rfl
    (fun u h1 h2 => absurd h2 (by show ¬ u < 1; simp at h1; omega))

end Pool.P0222.Tests
