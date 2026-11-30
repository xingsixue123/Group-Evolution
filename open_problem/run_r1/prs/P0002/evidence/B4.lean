-- evidence: other Ev.achievableOnFamily_zero_arms_zero_rate
import Pool.P0002.Tests

/-- `AchievableOnFamily` holds vacuously for the degenerate family `n = 0`, even with regret rate `0`
(which `not_achievableOnFamily_zero` shows is impossible for a genuine family): the range conditions
`1 ≤ nOf T ≤ T` are hypotheses, not conclusions. -/
theorem Ev.achievableOnFamily_zero_arms_zero_rate :
    Pool.P0002.AchievableOnFamily (fun _ => 0) (fun _ _ => 0) :=
  ⟨1, 0, 0, one_pos, fun _ _ h _ => absurd h (by norm_num)⟩
