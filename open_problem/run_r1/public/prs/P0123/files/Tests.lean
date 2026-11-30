import Pool.P0123.Final

/-!
# Tests for the concrete parameters and the main theorems

* `kT_four`, `NEf_four`, `Df_two_four`, `Bt0_two_four` (computed): for `n = 2, T = 4`: `k = 3`, `NE = 8`, `D = 3`
  threads, coarsest epoch `B₀ = 4` units (so `NE/B₀ = 2 = n`).
* `hyp_instance`, `regretT_instance`: the regime holds and the explicit bound applies to the concrete machine at
  `(n, T) = (2, 4)`.
* `trivQ_regret` (one arm): the trivial machine has regret `0`.
* `query_bound_bites` (control): at `n = T = 1` the query bound `10¹²·log(nT)¹²` is `0`, so a learner with even one
  free query would violate `ExplicitKQuery` there; the theorem uses the query-free `trivQ` for `n = 1`.
-/

namespace Pool.P0123.Tests

open Pool.P0123

lemma kT_four : kT 4 = 3 := by decide
lemma NEf_four : NEf 4 = 8 := by decide
lemma Df_two_four : Df 2 4 = 3 := by decide
lemma Bt0_two_four : Btf 2 4 0 = 4 := by decide

lemma hyp_instance : Pool.P0113.Hyp (prmT 2 4) (NEf 4) := hyp (by norm_num) (by norm_num)

lemma regretT_instance (ℓ : Pool.P0001.LossSeq 2) :
    (machT 2 4 (by norm_num) (by norm_num)).toQ.regret ℓ 4 ≤ Bnd 2 4 :=
  regretT (by norm_num) (by norm_num) ℓ

lemma trivQ_regret (ℓ : Pool.P0001.LossSeq 1) (T : ℕ) : (trivQ 1).regret ℓ T = 0 := regret_one _ ℓ T

lemma query_bound_bites : ¬ ((1 : ℝ) ≤ 10 ^ 12 * Real.log ((1 : ℕ) * (1 : ℕ)) ^ 12) := by
  simp

end Pool.P0123.Tests
