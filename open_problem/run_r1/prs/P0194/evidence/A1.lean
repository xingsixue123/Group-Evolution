-- evidence: other Ev.condLoss_two
import Pool.P0194.Tests

open Pool.P0001 Pool.P0194

namespace Ev

/-- P0194's test instance with BASE weight `2` and all other round weights `0` (allowed by `ParD`). -/
noncomputable abbrev parW : ParD 2 (Fin 1) := { Pool.P0194.Tests.par with wB := 2, wE := 0, xr := fun _ => 0 }

/-- With every loss equal to `1`, the "expected loss of round `u` given the past" `condLoss` equals `2`: the round-coin
weights `wR` of `ParD` need not form a probability law, so `condLoss` is not an expected loss in general. -/
theorem condLoss_two (ωs : Fin 1 → Bool) (φ : ℕ → ℕ → ℕ → Fin parW.K → Fin 1 → Bool) (ω : ℕ → RC parW) (u : ℕ) :
    condLoss parW (fun _ _ => true) ωs φ ω u = 2 := by
  rw [condLoss_eq parW _ ωs φ (by decide) ω u]
  simp [bPol, Pool.P0194.Tests.cst]

end Ev
