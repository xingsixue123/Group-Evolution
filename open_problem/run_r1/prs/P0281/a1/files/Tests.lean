import Pool.P0281.TwinArr

/-!
# Tests for `algT_arr_twin`

The left-hand side of `algT_arr_twin` is an AVERAGE over the sampling/filter arrays: P0091's array weights are
nonnegative and sum to one on P0116's array type for the twin machine (the form P0246/P0258's machine bound uses).
-/

namespace Pool.P0281.Tests

attribute [local instance] Pool.P0082.coinFintype

/-- The array weights of `algT_arr_twin` sum to one. -/
theorem wtv_sum_one {n : ℕ} {ι : Type} [LinearOrder ι] [Fintype ι] (M0 : Pool.P0201.MPar n ι) (η ε : ℝ) (L N G : ℕ)
    (γ wE : ℝ) (KM : ℕ) [NeZero N] (T : ℕ) :
    ∑ arr : Pool.P0116.Arr (Pool.P0201.pp (Pool.P0245.mTwin M0 η ε L N G γ wE KM)) T → Bool,
      Pool.P0048.wtv (Pool.P0091.pC M0.ps M0.q) arr = 1 :=
  Pool.P0048.sum_wtv _

/-- The array weights of `algT_arr_twin` are nonnegative (rates `ps, q ∈ [0,1]` from `MPar`). -/
theorem wtv_nonneg {n : ℕ} {ι : Type} [LinearOrder ι] [Fintype ι] (M0 : Pool.P0201.MPar n ι) (η ε : ℝ) (L N G : ℕ)
    (γ wE : ℝ) (KM : ℕ) [NeZero N] (T : ℕ)
    (arr : Pool.P0116.Arr (Pool.P0201.pp (Pool.P0245.mTwin M0 η ε L N G γ wE KM)) T → Bool) :
    0 ≤ Pool.P0048.wtv (Pool.P0091.pC M0.ps M0.q) arr := by
  have h1 := M0.hps; have h2 := M0.hq
  exact Pool.P0048.wtv_nonneg (fun x => by
      rcases x with ⟨s, c⟩; cases s <;> simp [Pool.P0091.pC, Pool.P0073.qOfT] <;> linarith)
    (fun x => by rcases x with ⟨s, c⟩; cases s <;> simp [Pool.P0091.pC, Pool.P0073.qOfT] <;> linarith) arr

end Pool.P0281.Tests
