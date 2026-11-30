import Pool.P0284.Memory

/-! Tests for the concrete one-level family. -/

namespace Pool.P0284.Tests

open Pool.P0284 Pool.P0261

/-- The process horizon rounds up to a power of two: `Tp 5 = 8`, `Tp 8 = 8`, `Tp 1 = 1`. -/
example : Tp 5 = 8 ∧ Tp 8 = 8 ∧ Tp 1 = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> unfold Tp <;> norm_num [Nat.clog]

/-- Value check: `Tp` rounds up (`Tp 9 = 16`). -/
example : Tp 9 = 16 := by unfold Tp; norm_num [Nat.clog]

/-- `Kq = ⌈1/q⌉`: `Kq (1/32) = 32`. -/
example : Kq (1 / 32) = 32 := by unfold Kq; norm_num

/-- BASE's weight is `q/2`. -/
example (A : Pool.P0050.CoinAlg 1) : (famM 1 64 (1 / 32) A).P.wB = 1 / 64 := by
  rw [famM_wB]; norm_num

/-- At `n = 1`, `T = 64`, `q = 1/32`: the round kinds form a law, the slot capacity holds, P0201's intended regime
holds, and the machine is homogeneous. -/
example (A : Pool.P0050.CoinAlg 1) :
    (famM 1 64 (1 / 32) A).P.IsLaw ∧ (famM 1 64 (1 / 32) A).Intended (Tp 64) ∧
      ∑ j, (famM 1 64 (1 / 32) A).P.sl j ≤ (famM 1 64 (1 / 32) A).Ns ∧ Pool.P0173.CoinHom (machF 1 64 (1 / 32) A) :=
  ⟨famM_isLaw 1 64 _ A (by norm_num) le_rfl, famM_intended 1 64 _ A (by norm_num) le_rfl, famM_cap 1 64 _ A,
    machF_hom 1 64 _ A⟩

/-- Negative control: with `q = 4` (BASE weight `2`) the round kinds are not a law. -/
example (A : Pool.P0050.CoinAlg 1) : ¬ (P0 1 64 4 A).IsLaw := by
  intro h
  have := Pool.P0202.wB_le_one (P0 1 64 4 A) h
  have e : (P0 1 64 4 A).wB = 4 / 2 := rfl
  rw [e] at this; norm_num at this

/-- BASE's coefficient `wB + X₁ + κ` stays below `2·wB` (`X₁, κ ≤ q/4`) at `q = 1/32`. -/
example : ∑ j : Fin (Dn (Tp 64)), (Sl 1 (Tp 64) : ℝ) * xr 1 (Tp 64) (KcF 1 64 (1 / 32)) j ≤ (1 / 32) / 4 :=
  (slot_weights_le 1 64 (1 / 32) (by norm_num)).1

/-- **Memory** at `n = 1`, `T = 64`, `q = 1/32`: at most `bits(A) + Cmem·Lg^26`. -/
example (A : Pool.P0050.CoinAlg 1) : (machF 1 64 (1 / 32) A).toMachine.memBits ≤
    A.toMachine.memBits + 160 * 600001 ^ 2 * 5 ^ 26 * Pool.P0161.Lg 1 64 ^ 26 :=
  memBits_machF_Lg 1 64 _ A le_rfl (by norm_num) (by norm_num) le_rfl (by norm_num)

/-- At `n = 2`, `T = 64`, `q = 1/32` (`n/T ≤ q`): law, intended regime, capacity, homogeneity, and `s ≥ 1`, `N = ⌈s⌉`. -/
example (A : Pool.P0050.CoinAlg 2) :
    (famM 2 64 (1 / 32) A).P.IsLaw ∧ (famM 2 64 (1 / 32) A).Intended (Tp 64) ∧
      ∑ j, (famM 2 64 (1 / 32) A).P.sl j ≤ (famM 2 64 (1 / 32) A).Ns ∧ Pool.P0173.CoinHom (machF 2 64 (1 / 32) A) ∧
        1 ≤ sA 2 64 (1 / 32) ∧ NA 2 64 (1 / 32) = ⌈sA 2 64 (1 / 32)⌉₊ :=
  ⟨famM_isLaw 2 64 _ A (by norm_num) le_rfl, famM_intended 2 64 _ A (by norm_num) le_rfl, famM_cap 2 64 _ A,
    machF_hom 2 64 _ A, one_le_sA 2 64 _ (by norm_num) (by norm_num), NA_eq 2 64 _ (by norm_num) (by norm_num)⟩

/-- ALG constants evaluated at `n = 2`, `T = 64`, `q = 1/32`: `s = 1`, so `N = G = 1` and `η = γ = κ = 1`. -/
example : sA 2 64 (1 / 32) = 1 ∧ NA 2 64 (1 / 32) = 1 ∧ ηA 2 64 (1 / 32) = 1 := by
  have h : sA 2 64 (1 / 32) = 1 := by unfold sA Tp; norm_num [Nat.clog]
  refine ⟨h, ?_, ?_⟩ <;> simp only [NA, ηA, h] <;> norm_num

end Pool.P0284.Tests
