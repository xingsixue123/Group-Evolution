import Pool.P0255.Probe2
import Pool.P0223.Tests

namespace Pool.P0255.Tests

open Finset Pool.P0001 Pool.P0194 Pool.P0223.Tests Pool.P0255

/-- P0223's test instance with a large margin at round `1` only. -/
noncomputable abbrev parBig1 : ParD 2 (Fin 1) := { parΛ with Λ := fun _ c => if c = 1 then 100 else 0 }

/-- **The check-round maximum excludes the last round.** For the copy entering at round `0` with window end `2`, the
check rounds are `[0, 1)`: `ΛMc = 0`, while P0223's all-round `ΛM` (over `[0, 2)`) is `100`. -/
theorem ΛMc_excludes_last : ΛMc parBig1 2 0 = 0 ∧ Pool.P0223.ΛM parBig1 2 0 = 100 := by
  have hE : parBig1.E 0 = 0 := rfl
  constructor
  · unfold ΛMc
    rw [hE, dif_pos ⟨0, by simp⟩]
    simp
  · unfold Pool.P0223.ΛM
    rw [hE, dif_pos ⟨0, by simp⟩]
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun c hc => ?_
      simp only [parBig1]; split_ifs <;> norm_num
    · have h1 : (1 : ℕ) ∈ Finset.Ico 0 2 := by simp
      have := Finset.le_sup' (fun c => parBig1.Λ 0 c) h1
      simpa [parBig1] using this

/-- **Positive jumps only**: into a thread at the floor there is no jump to pay for (`WjP = ∅`). -/
theorem WjP_floor {n : ℕ} {ι : Type} [LinearOrder ι] [Fintype ι] (P : ParD n ι) (ℓ : LossSeq n) (ωs : ι → Bool)
    (φ : ℕ → ℕ → ℕ → Fin P.K → ι → Bool) (hD : 0 < P.D) (hLv : 0 < P.Lv) (hlev : ∀ r a, P.lev r a + 1 < P.Lv)
    (ω : ℕ → RC P) (T : ℕ) (xf : ℝ) (j : Fin P.D) (hj : P.xr j ≤ xf) :
    Pool.P0255.WjP P ℓ ωs φ hD hLv hlev ω T xf j = ∅ := by
  unfold Pool.P0255.WjP; rw [if_pos hj]

end Pool.P0255.Tests
