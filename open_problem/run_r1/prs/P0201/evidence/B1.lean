-- evidence: other Ev.clock_stuck_Tc0
import Pool.P0201.Tests

open Pool.P0201 Pool.P0201.Tests

/-- The test instance with clock cap `Tc = 0` (allowed by `MPar`). -/
noncomputable abbrev m0 : MPar 2 (Fin 1) := { mp 0 with Tc := 0 }

/-- With `Tc = 0` the clock after the dummy round is still `0`, so machine round `1` is again a dummy round: the
docstring's "machine round `t ≥ 1` runs process round `t − 1`" needs `Tc ≥ t`, which `MPar` does not require. -/
theorem Ev.clock_stuck_Tc0 (y : Yc m0) (b : Bool) (z : Zc m0) :
    (((mach m0).upd 0 (mach m0).s0 y b z).2.2.2.2 : ℕ) = 0 := by
  simp [mach, updM, Pool.P0104.capF]
