import Pool.P0027.Statement

/-!
# Statements: explicit play-blind one-free-query learners, and the single-query rate `Õ(n^{1/3}T^{2/3})`

* `FOLearners`: for all `1 ≤ n ≤ T` there is a P0015 one-query machine `A : QMachine n 1` that is P0027-play-blind
  (its state update never reads the played arm's bit), with `memBits ≤ 10^27·log(nT)^26` and expected regret `≤ 10^30·√(nT)·log(nT)^27` against every oblivious binary loss sequence
  over `T` rounds. This is P0027's hypothesis `PlayBlindLearners` with explicit constants.
  The learners are time-dependent: their update reads the day index (P0015 QMachines may use the round number for
  free). Their memory bound counts the machine's states only and excludes the round counter. P0027 then adds the
  clock explicitly via `withClock` (`log₂(T+1)` extra bits, `Machine.memBits_withClock`), so the memory bound in
  `ProbeRate` (homogeneous machines) does count it.
* `ProbeRate` is P0027's conclusion, unchanged: a P0001 `Family` of homogeneous single-query machines with
  `MemoryBound F C k` and `RegretBound F` for `C'·n^{1/3}T^{2/3}·log(nT)^{k'}`, for all `1 ≤ n ≤ T`.
-/

open Pool.P0001 Pool.P0015

namespace Pool.P0147

/-- Play-blind one-free-query learners with explicit polylogarithmic constants. -/
def FOLearners : Prop :=
  ∀ n T : ℕ, 1 ≤ n → n ≤ T → ∃ A : QMachine n 1, Pool.P0027.PlayBlind A ∧
    A.memBits ≤ 10 ^ 27 * Real.log (n * T) ^ 26 ∧
    ∀ ℓ : LossSeq n, A.regret ℓ T ≤ 10 ^ 30 * Real.sqrt (n * T) * Real.log (n * T) ^ 27

/-- The single-query rate of P0027: homogeneous single-query machines, polylog bits,
regret `Õ(n^{1/3}T^{2/3})` for all `1 ≤ n ≤ T`. -/
abbrev ProbeRate : Prop := Pool.P0027.ProbeRate

end Pool.P0147
