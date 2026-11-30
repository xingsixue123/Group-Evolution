import Pool.P0208.Tails
import Pool.P0203.Tests

/-! Tests for the slot tails, on P0203's instance `parL` (P0194's test instance with `Lv = 2`: one copy, one thread
with one slot, `x = 1/2`). -/

open Finset Pool.P0001 Pool.P0194 Pool.P0203 Pool.P0203.Tests Pool.P0208

namespace Pool.P0208.Tests

/-- The bridge to P0186 instantiates (the level hypotheses hold for `parL`). -/
theorem presAct_iff_parL (ℓ : LossSeq 2) (ω : ℕ → RC parL) (φ : ℕ → ℕ → ℕ → Fin parL.K → Fin 1 → Bool)
    (s s' : ℕ) :
    Pool.P0186.PresAct parL.E parL.thr0 parL.θ parL.R parL.K parL.D parL.Lv parL.Bt parL.lev
      (Pool.P0176.dzUpd parL.D parL.Lv parL.sl 1 1 parL.xr (ℓr parL ℓ) (rhD parL ℓ ω) parL.lay (zc parL ω)) ∅
      (fun _ => true) φ 0 s s' ↔ ∀ u, s ≤ u → u < s' → (0 : Fin 1) ∈ active parL ℓ ω (fun _ => true) φ u :=
  presAct_iff parL ℓ ω (fun _ => true) φ (by norm_num) (by norm_num) (fun _ _ => by norm_num) 0 s s'

/-- **The rate-floor width, numerically**: with `x = 1/2 = xmin` and `L = 1`, the width on an interval of length
`4` is at most `2√8 + 4`. -/
theorem widV_len_parL (s : ℕ) :
    Pool.P0158.widV (∑ u ∈ Ico s (s + 4), rS parL 0 u) (Pool.P0158.rmax1 (rS parL 0) s (s + 4)) 1 ≤
      2 * √(1 * (((s + 4 - s : ℕ) : ℝ) / (1 / 2))) + 2 * 1 / (1 / 2) :=
  widV_le_len parL 0 (xmin := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (fun _ => le_rfl) s (s + 4)

/-- `rS_le` is tight on `parL`: the round range of the copy is exactly `1/x = 2`. -/
theorem rS_parL (u : ℕ) : rS parL 0 u = 2 := by
  have h0 : Pool.P0065.curT parL.E parL.thr0 parL.D parL.Bt 0 u = 0 :=
    Nat.le_zero.1 (Pool.P0065.curT_le_thr0 (E := parL.E) (thr0 := parL.thr0) (D := parL.D) (Bt := parL.Bt) 0 u)
  simp only [rS, Pool.P0191.rC, Pool.P0191.xrN, h0]
  norm_num

/-- **Negative control for the floor**: a floor above the actual rate is not admissible (`xmin = 1` fails
`xmin ≤ x = 1/2`), and indeed `rS = 2 > 1 = 1/xmin`, so `rS_le`'s conclusion fails without its hypothesis. -/
theorem floor_needed : ¬ ((1 : ℝ) ≤ parL.xr 0) ∧ ¬ (rS parL 0 0 ≤ 1 / 1) := by
  refine ⟨by norm_num, ?_⟩
  rw [rS_parL]; norm_num

end Pool.P0208.Tests
