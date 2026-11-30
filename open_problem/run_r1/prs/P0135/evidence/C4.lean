-- evidence: other Ev.falign_beyond_R Pool.P0135.HypB
import Pool.P0135.WalkB

open Pool.P0135

/-- With one thread (`R = 1`, `B 0 = 2`, `T = 4`), a finest copy entering at round 2 and covered at the finest
boundary 4 violates `HypB` only because of the value `B 1 = 3` of a level that does not exist (`1 ≥ R`):
`falign` quantifies over every `j`, not only `j < R`. -/
theorem Ev.falign_beyond_R :
    ¬ HypB 1 4 (fun r => if r = 0 then 2 else 3) (fun _ _ => Out.bad)
      (fun u => if u = 2 then Out.cov 4 else Out.bad) := by
  intro h
  have := h.falign 2 4 (by norm_num) (by simp) 1 3 (by decide) (by norm_num) (by norm_num)
  revert this; decide
