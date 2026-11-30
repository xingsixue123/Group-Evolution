import Pool.P0270.Bridge
import Pool.P0207.Tests

/-! Tests for the bad-start bridge. -/

namespace Pool.P0270.Tests

open Pool.P0001 Pool.P0194 Pool.P0176 Pool.P0207.Tests2

/-- **`nBad_eq` instantiates** on P0207's entry-order instance `parBig` (`lay = sortLay`, `lev = levTh 0`) at horizon
`T = 2`, for every coin prefix, sampling/filter bits and comparator choice: the layout and schedule hypotheses hold by
definition. -/
example (ℓ : LossSeq 2) (rc0 : RC parBig) (yy : Fin 2 → RC parBig) (ωs : Fin 2 → Bool)
    (φ : ℕ → ℕ → ℕ → Fin parBig.K → Fin 2 → Bool) (cstar : ℕ → ℕ → Fin 2) (j : ℕ) :=
  nBad_eq parBig ℓ rc0 rfl (Ld := 0) rfl yy ωs φ cstar j

/-- **`outMix_congr` is not vacuous about the horizon**: two update rules that differ only at units `≥ T` give the same
mixed outcome; here at `T = 0` any two rules agree (no unit before the horizon). -/
example (upd upd' : ℕ → (ℕ → ℕ → Finset (Fin 2)) → (Fin 2 → ℕ → ℝ) → Finset (Fin 2) → (Fin 2 → ℝ) × Finset (Fin 2))
    (U U' : Fin 2 → ℕ → (ℕ → ℕ → Finset (Fin 2)) → (Fin 2 → ℕ → ℝ) → Finset (Fin 2) → (Fin 2 → ℝ) × Finset (Fin 2))
    (ωs : Fin 2 → Bool) (φ : ℕ → ℕ → ℕ → Fin 3 → Fin 2 → Bool) (c : Fin 2) :
    Pool.P0186.outMix (fun c : Fin 2 => c.val) (fun _ => 0) 1 1 3 1 2 (fun _ => 1) (fun _ _ => 0) upd ∅ U
        (fun _ => ∅) 0 0 ωs φ c =
      Pool.P0186.outMix (fun c : Fin 2 => c.val) (fun _ => 0) 1 1 3 1 2 (fun _ => 1) (fun _ _ => 0) upd' ∅ U'
        (fun _ => ∅) 0 0 ωs φ c :=
  outMix_congr _ _ _ _ _ _ _ _ _ ∅ (fun _ => ∅) 0 0 ωs φ (fun a ha => absurd ha (Nat.not_lt_zero a))
    (fun _ a ha => absurd ha (Nat.not_lt_zero a)) c

end Pool.P0270.Tests
