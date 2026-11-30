import Pool.P0021.Statement

/-!
# Statement: K-query learners with Õ(√(nT)) regret, hence the single-query block rate, unconditionally

* `ExplicitKQuery`: for all `1 ≤ n ≤ T` there is a `K`-query machine (P0015 `QMachine n K`) with
  `K ≤ 10¹²·log(nT)¹²` free queries per day, at most `4·10²⁴·log(nT)²⁵` bits of memory (`log₂` of its state count;
  the machine reads the day index, so the clock is not counted here), and regret at most
  `6·10¹⁵·√(nT)·log(nT)¹⁵` on every loss sequence over `T` days.
* The proved theorems (in `Final.lean`):
  - `Pool.P0123.explicitKQuery : ExplicitKQuery`;
  - `Pool.P0123.kQueryLearners : Pool.P0021.KQueryLearners` (P0021's hypothesis);
  - `Pool.P0123.blockRate : Pool.P0021.BlockRate` (P0021's conclusion: homogeneous single-query machines, polylog
    memory, regret `C'·(n^{1/3}T^{2/3} + n√T)·log(nT)^{k'}` for all `1 ≤ n ≤ T`).
-/

namespace Pool.P0123

open Pool.P0001 Pool.P0015

/-- Explicit K-query learners: polylog queries and memory, regret `6·10¹⁵·√(nT)·log(nT)¹⁵`. -/
def ExplicitKQuery : Prop :=
  ∀ n T : ℕ, 1 ≤ n → n ≤ T →
    ∃ (K : ℕ) (A : QMachine n K), (K : ℝ) ≤ 10 ^ 12 * Real.log (n * T) ^ 12 ∧
      A.memBits ≤ 4 * 10 ^ 24 * Real.log (n * T) ^ 25 ∧
      ∀ ℓ : LossSeq n, A.regret ℓ T ≤ 6 * 10 ^ 15 * Real.sqrt (n * T) * Real.log (n * T) ^ 15

end Pool.P0123
