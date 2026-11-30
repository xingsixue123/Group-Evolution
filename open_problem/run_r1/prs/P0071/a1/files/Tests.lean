import Pool.P0071.Regret

/-! Non-vacuity of `Pool.P0071.expected_bound`: all of its hypotheses are discharged for a concrete instance (one
arm, two epochs, `L = K = 1`, zero losses, the zero-loss learner, `ps = 1/2`, `q = 1/4`), so the theorem applies. -/

open Finset Pool.P0061 Pool.P0071

namespace Pool.P0071.Tests

example : True := by
  have _h := expected_bound (n := 1) (NE := 2) (L := 1) (K := 1) (1 : ℝ) 1 (fun _ _ => (0 : ℝ)) (0 : Fin 1)
    (fun _ => 0) (fun _ _ => 0) 0 1 3 (by norm_num) le_rfl (by norm_num) (fun _ _ => rfl)
    (ps := 1 / 2) (q := 1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ _ _ _ => by norm_num) (fun _ _ => by norm_num)
  trivial

end Pool.P0071.Tests
