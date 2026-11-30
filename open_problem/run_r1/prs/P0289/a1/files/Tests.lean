import Pool.P0289.Probe
import Pool.P0281.Tests

namespace Pool.P0289.Tests

open Pool.P0289 Pool.P0207.Tests2 Pool.P0281.Tests

attribute [local instance] Pool.P0082.coinFintype

/-- `probeK1` in closed form: `2·(Σ_j sl_j)·Σ_j x_j`. -/
theorem probeK1_eq {n : ℕ} {ι : Type} [LinearOrder ι] [Fintype ι] (P : Pool.P0194.ParD n ι) :
    probeK1 P = 2 * (∑ j : Fin P.D, (P.sl j : ℝ)) * ∑ j : Fin P.D, P.xr j := by
  unfold probeK1; rw [← Finset.sum_mul]; ring

open Classical in
/-- **`exp_goodTermP2_twin` instantiated** on `mTwin (mC 0) 1 (1/8) 1 1 1 1 (1/4) 2` (P0281's test machine with
rule margins `0`) at horizon `T = 2`, with every hypothesis discharged (`Λbar ≡ 0`, floor `xf = 0`). -/
theorem exp_goodTermP2_twin_inst (ℓ : Pool.P0001.LossSeq 2)
    (rc₀ : Pool.P0194.RC (Pool.P0245.mTwin (mC 0) 1 (1 / 8) 1 1 1 1 (1 / 4) 2).P) : True := by
  have h := exp_goodTermP2_twin (mC 0) 1 (1 / 8) 1 1 1 1 (1 / 4) 2 (by norm_num) (by norm_num)
    (fun r a => by
      change Pool.P0085.levTh 0 (fun _ => 1) r a + 1 < 2
      unfold Pool.P0085.levTh
      exact Nat.lt_of_le_of_lt (Nat.add_le_add_right (Pool.P0062.levPR_le _ _) 1) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl parBig_isLaw le_rfl
    (κ := 1) (Lc := 1) (by norm_num) (by norm_num) (T := 2) (by norm_num) ℓ rc₀
    (by exact Pool.P0191.layOK_sort _)
    (Ls := 1) (xmin := 1 / 106) (M := 106) (ρ := 1) (nn := 1) (TT := 0) (Θ := 0)
    (by norm_num) (by norm_num) (by norm_num)
    (fun _ => show (1 / 106 : ℝ) ≤ 1 / 106 from le_rfl) (by norm_num) le_rfl (by norm_num) (by norm_num)
    (fun _ => show (0 : ℕ) < 1 by norm_num)
    (fun i _ => show ((1 : ℕ) : ℝ) ≤ 1 * ((1 : ℕ) : ℝ) by norm_num)
    (show (1 : ℝ) / Pool.P0191.xrN (fun _ : Fin 1 => (1 / 106 : ℝ)) 0 ≤ 106 by simp [Pool.P0191.xrN])
    (fun i hi => by
      have : ¬ i < 1 := by omega
      show (1 : ℝ) / Pool.P0191.xrN (fun _ : Fin 1 => (1 / 106 : ℝ)) i ≤ max 106 (0 / (1 * ((1 : ℕ) : ℝ)))
      simp [Pool.P0191.xrN, this])
    0 (fun _ => le_rfl) (by norm_num) (show (0 : ℝ) ≤ 4 by norm_num) (fun _ => 0) (fun _ => le_rfl) (fun _ _ _ => le_rfl)
    (fun _ _ _ => le_rfl) 0 le_rfl
  trivial

end Pool.P0289.Tests
