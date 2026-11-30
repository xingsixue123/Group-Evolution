-- evidence: other Ev.onFamily_vacuous
import Pool.P0002.Tests
open Pool.P0002
/-- `AchievableOnFamily` holds for the impossible rate `0` on the degenerate family `n = 0`:
its `1 ≤ nOf T` is a hypothesis, not a conjunct, so degenerate families make it vacuous
(compare `not_achievableOnFamily_zero` on `n = 2`). -/
theorem Ev.onFamily_vacuous : AchievableOnFamily (fun _ => 0) (fun _ _ => 0) :=
  ⟨1, 0, 0, one_pos, fun T _ h1 _ => absurd h1 (by norm_num)⟩
