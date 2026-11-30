import Pool.P0161.Recursion

/-!
# Statement: the open problem reduces to a one-level Design-Z step

* `Pool.P0161.DZStep c k` (in `Pool.P0161.Defs`): from ANY homogeneous base machine `MB` with regret `≤ RB`
  over horizon `⌈4qT⌉` (on every loss sequence), there is a homogeneous machine `M` for horizon `T` with
  `memBits M ≤ memBits MB + c·Lg^k` and regret `≤ c·Lg^k·(√(nT/q) + RB)` on every loss sequence,
  for all `1 ≤ n ≤ T` and every `q` with `n/T ≤ q` and `q·c·Lg^k ≤ 1` (`Lg = log(nT) + 1`).
* `main`: `DZStep c k → MinimaxPolylogAchievable` (P0001's positive resolution: homogeneous
  machines, `MemoryBound`, regret `C'·√(nT)·log(nT)^k'` for all `1 ≤ n ≤ T`).
* `converse`: `MinimaxPolylogAchievable → ∃ c k, DZStep c k`. So `DZStep` is EQUIVALENT to the target;
  it is a one-level statement (one base, one horizon extension by the factor `1/(4q)`).
-/

open Pool.P0001

namespace Pool.P0161

theorem main {c : ℝ} {k : ℕ} (h : DZStep c k) : MinimaxPolylogAchievable :=
  minimax_of_DZStep h

theorem converse (h : MinimaxPolylogAchievable) : ∃ (c : ℝ) (k : ℕ), DZStep c k :=
  dzstep_of_minimax h

end Pool.P0161
