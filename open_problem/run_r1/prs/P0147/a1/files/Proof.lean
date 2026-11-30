import Pool.P0147.Final
import Pool.P0147.Statement
import Pool.P0027.Proof

/-!
# Proofs of `FOLearners` and of P0027's `ProbeRate`

For `n = 1`, a one-state machine (regret `0` by P0121's `regret_one`). For `n ≥ 2`, P0128's machine
`fom (pF n T (ηF n T))` with `Final.regret_final` and `Final.memBits_final`; play-blindness is P0128's `playBlind_fom`.
Then P0027's `probeRate_of_playBlindLearners`.
-/

open Pool.P0001 Pool.P0015

namespace Pool.P0147

/-- A one-state one-query machine: plays arm `0` and queries arm `0`. -/
noncomputable def triv1 (n : ℕ) [NeZero n] : QMachine n 1 where
  State := Unit
  init := PMF.pure ()
  act _ _ := PMF.pure (0, fun _ => 0)
  next _ _ _ _ := PMF.pure ()

theorem triv1_memBits (n : ℕ) [NeZero n] : (triv1 n).memBits = 0 := by
  show Real.logb 2 (Fintype.card Unit) = 0
  rw [Fintype.card_unit]; simp

theorem playBlind_triv1 (n : ℕ) [NeZero n] : Pool.P0027.PlayBlind (triv1 n) := fun _ _ _ _ _ _ => rfl

open Classical in
/-- **Explicit play-blind one-free-query learners.** -/
theorem foLearners : FOLearners := by
  intro n T hn hnT
  have hlog : 0 ≤ Real.log ((n : ℝ) * T) := by
    apply Real.log_nonneg
    have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h2 : (1 : ℝ) ≤ T := by exact_mod_cast hn.trans hnT
    nlinarith
  rcases Nat.lt_or_ge n 2 with h | h
  · obtain rfl : n = 1 := by omega
    haveI : NeZero (1 : ℕ) := ⟨one_ne_zero⟩
    refine ⟨triv1 1, playBlind_triv1 1, ?_, fun ℓ => ?_⟩
    · rw [triv1_memBits]; positivity
    · rw [Pool.P0121.TClaim.regret_one]; positivity
  · haveI : NeZero n := ⟨by omega⟩
    haveI := Par.pF_Ns n T (Par.ηF n T)
    exact ⟨_, Pool.P0128.playBlind_fom _ _ _, Final.memBits_final h hnT _, Final.regret_final h hnT⟩

/-- P0027's hypothesis, discharged. -/
theorem playBlindLearners : Pool.P0027.PlayBlindLearners := by
  refine ⟨10 ^ 27, 10 ^ 30, 26, 27, fun n T hn hnT => ?_⟩
  obtain ⟨A, h1, h2, h3⟩ := foLearners n T hn hnT
  exact ⟨A, h1, h2, h3⟩

/-- **The single-query rate `Õ(n^{1/3}T^{2/3})` with polylog memory, for all `1 ≤ n ≤ T`** (P0027's `ProbeRate`). -/
theorem probeRate : ProbeRate := Pool.P0027.probeRate_of_playBlindLearners playBlindLearners

end Pool.P0147
