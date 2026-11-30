import Pool.P0245.Glue
import Pool.P0217.Tests

namespace Pool.P0245.Tests

open Pool.P0236 Finset Pool.P0001 Pool.P0194 Pool.P0201 Pool.P0206.Tests Pool.P0245

/-- The finite-twin machine built from P0206's two-copy instance `mq2` (`L = 0`, `N = G = 1`, `γ = 1`, `wE = 1/4`,
`ε = 1/8`, `η = 1`, `KM = 1`): its ALG is `withTwin`, and its ALG state is finite (P0201's `fA` field). -/
example (lam : ℝ) : (mTwin (mq2 lam) 1 (1 / 8) 0 1 1 1 (1 / 4) 1).P =
    withTwin (mq2 lam).P 1 (1 / 8) 0 1 1 1 (1 / 4) ((mq2 lam).Ns + 1) 1 := rfl

/-- **Full instance of `algT_twin_le`** on `mTwin (mq2 lam) …` with `T = 1` (`T ≤ 2^L` with `L = 0`, `T ≤ KM = 1`):
every hypothesis is discharged (`isLaw2` for the round-kind law, P0206's level regime for `mq2`). -/
example (lam : ℝ) (ℓ : LossSeq 2) (rc₀ : RC (mTwin (mq2 lam) 1 (1 / 8) 0 1 1 1 (1 / 4) 1).P) (i : Fin 2)
    (arr : Pool.P0116.Arr (pp (mTwin (mq2 lam) 1 (1 / 8) 0 1 1 1 (1 / 4) 1)) 1 → Bool) :=
  algT_twin_le (mq2 lam) 1 (1 / 8) 0 1 1 1 (1 / 4) 1 (by norm_num) (by norm_num) (fun _ _ => by norm_num)
    one_pos one_pos (by norm_num) (by norm_num) zero_le_one (Pool.P0217.Tests.isLaw2 lam).2.1
    (Pool.P0217.Tests.isLaw2 lam) 1 (by norm_num) le_rfl ℓ rc₀ i arr

/-- **Two-round instance of `algT_twin_le`** (`L = 1`, `T = KM = 2`): every hypothesis is discharged; the prefix sum
now includes a nonempty prefix (round `1`, after one round coin), where the twin's integer state must track the
self-rounding ALG after an update. -/
example (lam : ℝ) (ℓ : LossSeq 2) (rc₀ : RC (mTwin (mq2 lam) 1 (1 / 8) 1 1 1 1 (1 / 4) 2).P) (i : Fin 2)
    (arr : Pool.P0116.Arr (pp (mTwin (mq2 lam) 1 (1 / 8) 1 1 1 1 (1 / 4) 2)) 2 → Bool) :=
  algT_twin_le (mq2 lam) 1 (1 / 8) 1 1 1 1 (1 / 4) 2 (by norm_num) (by norm_num) (fun _ _ => by norm_num)
    one_pos one_pos (by norm_num) (by norm_num) zero_le_one (Pool.P0217.Tests.isLaw2 lam).2.1
    (Pool.P0217.Tests.isLaw2 lam) 2 (by norm_num) le_rfl ℓ rc₀ i arr

/-- Positive control of the fit predicate: with `Ns ≥ |ι|` every prefix fits. -/
example (lam : ℝ) (ℓ : LossSeq 2) (rc₀ : RC (PG (mq2 lam).P 1 (1 / 8) 0 1 1 1 (1 / 4))) (ωs : Fin 2 → Bool)
    (φ : ℕ → ℕ → ℕ → Fin (PG (mq2 lam).P 1 (1 / 8) 0 1 1 1 (1 / 4)).K → Fin 2 → Bool) (u : ℕ)
    (ω' : Fin u → RC (PG (mq2 lam).P 1 (1 / 8) 0 1 1 1 (1 / 4))) :
    FitU (mq2 lam) 1 (1 / 8) 0 1 1 1 (1 / 4) 1 ℓ rc₀ ωs φ u ω' :=
  fun v _ => (Finset.card_le_univ _).trans (by simp)

/-- The memory corollary instantiated on the same machine (no hypotheses needed). -/
example (lam : ℝ) := memBits_mTwin_le (mq2 lam) 1 (1 / 8) 0 1 1 1 (1 / 4) 1

/-- Its twin part is a finite number on this instance: `Bmx 1 1 (1/4) = 4`. -/
example : Pool.P0236.Bmx 1 1 (1 / 4) = 4 := by
  unfold Pool.P0236.Bmx; norm_num

end Pool.P0245.Tests
