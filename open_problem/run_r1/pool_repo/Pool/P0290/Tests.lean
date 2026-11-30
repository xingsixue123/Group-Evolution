import Pool.P0290.Instance

/-! Tests for the ALG-term instance at P0284's family. -/

namespace Pool.P0290.Tests

open Pool.P0290 Pool.P0284 Pool.P0261

/-- The grid copy of arm `1` entering thread `2` at round `4` (`n = 2`, `T = 8`, `Tp = 8`, `D = 4`) is copy
`4·(4·2) + 2·2 + 1 = 37`. -/
example : ((cstarF 2 8 (1 : Fin 2) 2 4).1 : ℕ) = 37 := by
  have hD : Dn (Tp 8) = 4 := by unfold Dn Dp Tp; norm_num [Nat.clog, Nat.log]
  rw [cstarF_val 2 8 1 (by rw [hD]; norm_num) (by unfold Tp; norm_num [Nat.clog])
    (by unfold Bt Dp Tp; norm_num [Nat.clog, Nat.log])]
  rw [hD]; rfl

/-- Its entry round, thread and arm are the requested ones. -/
example : Pool.P0121.TM.E 2 (Tp 8) (Dn (Tp 8)) (cstarF 2 8 (1 : Fin 2) 2 4).1 = 4 ∧
    Pool.P0121.TM.thr0 2 (Tp 8) (Dn (Tp 8)) (cstarF 2 8 (1 : Fin 2) 2 4).1 = 2 ∧
    Pool.P0121.TM.arm 2 (Tp 8) (Dn (Tp 8)) (cstarF 2 8 (1 : Fin 2) 2 4).1 = 1 := by
  have hj : 2 < Dn (Tp 8) := by unfold Dn Dp Tp; norm_num [Nat.clog, Nat.log]
  have ha : 4 < Tp 8 := by unfold Tp; norm_num [Nat.clog]
  have hd : Bt (Tp 8) 2 ∣ 4 := by unfold Bt Dp Tp; norm_num [Nat.clog, Nat.log]
  exact ⟨cstarF_E 2 8 1 hj ha hd, cstarF_thr 2 8 1 hj ha hd, cstarF_arm 2 8 1 hj ha hd⟩

/-- Coarse threads: at `n = 2`, `Tp = 8`, thread 1 (`Bt = 4`, `2·4 ≥ 8`) is coarse, thread 2 (`Bt = 2`) is not. -/
example : czF 2 8 1 ∧ ¬ czF 2 8 2 := by
  unfold czF Bt Dp Tp; norm_num [Nat.clog, Nat.log]

/-- **The headline instance**, at `n = 2`, `T = 64`, `q = 1/32`: every hypothesis of P0281's `algT_arr_twin` is
discharged. -/
example (A : Pool.P0050.CoinAlg 2) (ℓ : Pool.P0001.LossSeq 2) (rc₀ : Pool.P0194.RC (famM 2 64 (1 / 32) A).P)
    (i : Fin 2) := algT_famM_raw 2 64 (1 / 32) A (by norm_num) (by norm_num) (by norm_num) le_rfl ℓ rc₀ i

end Pool.P0290.Tests
