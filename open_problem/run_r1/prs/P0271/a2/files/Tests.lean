import Pool.P0271.WalkBridge
import Pool.P0250.Tests
import Pool.P0207.Tests

/-!
# Tests for the array-averaged walk term
-/

namespace Pool.P0271.Tests

open Pool.P0271

/-! ### Weights: P0250's `walkW` as P0259's `walkRHS` -/

/-- On P0250's test thread schedule `bt4 = (4, 1, 1, …)` with `A = B = 1`, `ρ = 4`, one bad start per level:
`walkW = 10` (P0250's `walkW_bt4`), and the same value through `walkRHS` with the weights `aW` (any `NE`). -/
example (NE : ℕ) : Pool.P0259.walkRHS NE 2 Pool.P0250.Tests.bt4 (fun _ => 1) (aW 1 1 4 Pool.P0250.Tests.bt4)
    (Pool.P0250.ccP 1 1 Pool.P0250.Tests.bt4 2) = 10 := by
  rw [← walkW_eq_walkRHS Pool.P0250.Tests.bt4_pos NE 2 (fun _ => 1)]
  simpa using Pool.P0250.Tests.walkW_bt4

/-- The level weight times the previous epoch length is the per-thread weight of P0250. -/
example : (Pool.P0250.Tests.bt4 0 : ℝ) * aW 1 1 4 Pool.P0250.Tests.bt4 1 = 4 * (1 + 1 * √(1 : ℝ)) := by
  have := Bt_mul_aW (A := 1) (B := 1) (ρ := 4) Pool.P0250.Tests.bt4_pos (j := 1) one_ne_zero
  simpa [Pool.P0250.Tests.bt4] using this

/-- **Negative control**: at level `0` the weight is `0` while `ρ(A + B√Bt_0) = 8` here, so `Bt_mul_aW` needs
`j ≠ 0` (level `0` is P0186's `T·a₀` term, which P0250 charges separately). -/
theorem aW_zero : aW 1 1 4 (fun _ => 1) 0 = 0 ∧ (4 : ℝ) * (1 + 1 * √((1 : ℕ) : ℝ)) = 8 := by
  refine ⟨if_pos rfl, ?_⟩
  norm_num

/-! ### A `withAlgG` instance with the entry-order layout and the `levTh` schedule

P0207's instance `parBig` (one thread) with P0225's generalized ALG (`N = 1`, zero perturbation); its layout and
schedule hypotheses hold by `rfl`, its law and thread facts are P0207's. -/

open Pool.P0207.Tests2

/-- The test instance: P0207's `parBig` with P0225's generalized ALG (`N = 1`, zero perturbation). -/
noncomputable abbrev QB := Pool.P0225.withAlgG parBig 1 1 1 1 1 (1 / 4) (fun _ _ _ _ => 0)

theorem QB_lay : QB.lay = Pool.P0176.sortLay QB.sl := rfl
theorem QB_lev : QB.lev = Pool.P0085.levTh 0 QB.Bt := rfl
theorem QB_law : QB.IsLaw := parBig_isLaw
theorem QB_bt : Pool.P0065.BtHyp QB.D QB.Bt := parBig_bt

/-- **`nbad_eq_nbR` instantiated** on `QB` (`T = 2`, `Ld = Lt = 0`): the layout and schedule hypotheses hold by `rfl`.
(Instantiating `exp_walkW_split` on `QB` hits Lean's default recursion depth while elaborating its statement, so its
joint satisfiability is inherited from P0259's `exp_walkRHS_split` example on `parBig`, plus `QB_lay`, `QB_lev`,
`QB_law`, `QB_bt` and the weight facts above; it is not exhibited here.) -/
example (ℓ : Pool.P0001.LossSeq 2) (rc0 : Pool.P0194.RC QB) (yy : Fin 2 → Pool.P0194.RC QB)
    (arr : Pool.P0082.SlotC 2 QB.D 0 QB.K × Fin 2 → Bool) (j : ℕ) :=
  nbad_eq_nbR parBig 1 1 1 1 1 (1 / 4) (fun _ _ _ _ => 0) ℓ 0 0 2 QB_lay QB_lev rc0 yy arr
    (fun _ a => ⟨a % 2, Nat.mod_lt _ (by norm_num)⟩) j

end Pool.P0271.Tests
