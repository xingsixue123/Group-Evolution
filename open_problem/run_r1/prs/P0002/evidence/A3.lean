-- evidence: other Pool.P0002.Ev.achievableOnFamily_zero_arms_zero_rate
import Pool.P0002.Tests

namespace Pool.P0002.Ev

/-- `AchievableOnFamily` holds vacuously (even with rate 0) on the degenerate family `n = 0`,
because the range condition `1 ≤ nOf T` is a hypothesis, not a conjunct. -/
theorem achievableOnFamily_zero_arms_zero_rate :
    AchievableOnFamily (fun _ => 0) (fun _ _ => 0) :=
  ⟨1, 0, 0, one_pos, fun _ _ h _ => absurd h (by norm_num)⟩

end Pool.P0002.Ev
