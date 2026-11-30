import Pool.P0193.VarCert
import Pool.P0160.Tests

/-! Tests for piece-dependent certificate widths. -/

open Finset

namespace Pool.P0193.Tests

open Pool.P0030 Pool.P0061 Pool.P0160 Pool.P0160.Tests Pool.P0193

/-- `pieceW` on a two-member chain `[0, 1]` from `0` with entries `E 0 = 0`, `E 1 = 3` and horizon `5`: the pieces
are `[0, 3)` for member `0` and `[3, 5)` for member `1`; with `β f lo hi = hi − lo + f` the sum is `3 + (2 + 1)`. -/
theorem pieceW_two :
    pieceW (fun f : Fin 2 => if f = 0 then 0 else 3) 5 (fun f lo hi => ((hi - lo : ℕ) : ℝ) + (f : ℕ)) [0, 1] 0 = 6 := by
  simp [pieceW]; norm_num

/-- The Cauchy–Schwarz step is tight: `a = b = k = 1` gives `√1 + √1 = 2 = √(2·2)`. -/
theorem sqrt_add_sqrt_tight : √(1 : ℝ) + √(1 * 1) = √((1 + 1) * (1 + 1)) := by
  have : ((1 : ℝ) + 1) * (1 + 1) = 2 ^ 2 := by norm_num
  rw [this, Real.sqrt_sq (by norm_num)]; simp; norm_num

/-- **Positive control.** P0160's composed test (a cover member that retires at `2` inside the record `[0, 4)`)
through `cover_cert_sqrt` with `β₀ = 0`, `L = 0`: the per-piece hypothesis is P0160's `piece_R`. The conclusion
reads `Σ (AR − dR 0) ≤ 0`, i.e. `−2 ≤ 0`. -/
theorem cover_cert_sqrt_retiring :
    ∑ u ∈ Ico (E0 0) 4, (AR u - dR u 0) ≤
      0 + ((1 : ℕ) * 0 + 2 * √(0 * ((1 : ℕ) * (((4 - E0 0 : ℕ) : ℝ) * 0 + (1 : ℕ) * 0)))) + 0 + 0 +
        ∑ u ∈ Ico (E0 0) 4, (fun _ => (0 : ℝ)) u :=
  cover_cert_sqrt E0 4 dR dR AR AR (fun _ => 0) le_rfl le_rfl le_rfl le_rfl (Pres := fun f => f = 1)
    (fun f hf s s' _ _ hss _ => by
      subst hf
      have h := piece_R s s' hss
      simp only [Real.sqrt_zero, mul_zero, add_zero] at h ⊢
      linarith)
    (fun f hf => by simpa using hf) cov_R (by simp) (by simp)

/-- The conclusion of `cover_cert_sqrt_retiring` is not vacuous: its left side is exactly `−2`. -/
theorem retiring_lhs : ∑ u ∈ Ico (E0 0) 4, (AR u - dR u 0) = -2 := by
  simp [E0, AR, dR, Finset.sum_range_succ]; norm_num

end Pool.P0193.Tests
