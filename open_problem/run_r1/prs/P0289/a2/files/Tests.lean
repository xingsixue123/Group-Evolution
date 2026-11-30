import Pool.P0289.Probe
import Pool.P0281.Tests
import Pool.P0282.Tests

namespace Pool.P0289.Tests

open Pool.P0289 Pool.P0207.Tests2 Pool.P0281.Tests

attribute [local instance] Pool.P0082.coinFintype

/-- `probeK1` in closed form: `2·(Σ_j sl_j)·Σ_j x_j`. -/
theorem probeK1_eq {n : ℕ} {ι : Type} [LinearOrder ι] [Fintype ι] (P : Pool.P0194.ParD n ι) :
    probeK1 P = 2 * (∑ j : Fin P.D, (P.sl j : ℝ)) * ∑ j : Fin P.D, P.xr j := by
  unfold probeK1; rw [← Finset.sum_mul]; ring

/-- **How `probeK0` depends on the margin bound `Λbar`** (both branches of the floor split): changing `Λbar` changes
`probeK0` by exactly `Σ_j x_j·S'·(C_j + N_j)·(Λbar' j − Λbar j)` over the threads STRICTLY ABOVE the floor
(`xf < x_j`); threads at or below the floor contribute nothing (they pay only through `xf·T·S'`). -/
theorem probeK0_sub {n : ℕ} {ι : Type} [LinearOrder ι] [Fintype ι] (P : Pool.P0194.ParD n ι) (T : ℕ)
    (L xmin M ρ nn TT Θ : ℝ) (Θn : ℕ) (Λbar Λbar' : ℕ → ℝ) (ρ₀ xf : ℝ) :
    probeK0 P T L xmin M ρ nn TT Θ Θn Λbar' ρ₀ xf - probeK0 P T L xmin M ρ nn TT Θ Θn Λbar ρ₀ xf =
      ∑ j : Fin P.D, P.xr j * ((∑ j : Fin P.D, (P.sl j : ℝ)) *
        (((Finset.range T).filter (fun t => Pool.P0065.canonT P.D P.Bt t = j)).card
          + ((Finset.range T).filter (fun t => ∃ y, P.E y = t ∧ P.thr0 y = j)).card)) *
        (if xf < P.xr j then Λbar' j - Λbar j else 0) := by
  unfold probeK0
  rw [show ∀ a b c d : ℝ, a + b + c - (d + b + c) = a - d from fun a b c d => by ring, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

/-- **Negative control (floor branch)**: if every thread is at or below the floor, `probeK0` does not depend on `Λbar`
at all. -/
theorem probeK0_floor_indep {n : ℕ} {ι : Type} [LinearOrder ι] [Fintype ι] (P : Pool.P0194.ParD n ι) (T : ℕ)
    (L xmin M ρ nn TT Θ : ℝ) (Θn : ℕ) (Λbar Λbar' : ℕ → ℝ) (ρ₀ xf : ℝ) (hfl : ∀ j, P.xr j ≤ xf) :
    probeK0 P T L xmin M ρ nn TT Θ Θn Λbar' ρ₀ xf = probeK0 P T L xmin M ρ nn TT Θ Θn Λbar ρ₀ xf := by
  have h := probeK0_sub P T L xmin M ρ nn TT Θ Θn Λbar Λbar' ρ₀ xf
  rw [Finset.sum_eq_zero fun j _ => by rw [if_neg (not_lt.2 (hfl j)), mul_zero]] at h
  linarith

/-- **Both branches occur at P0261's multi-thread rates with a POSITIVE floor** (`n = 1`, `T = 16`, `Kc = 1`, five
threads, floor `xf = 1/4` from P0282): thread 1 (`x₁ = 1/2`) is strictly above the floor, so it is charged in
`probeK0`; thread 4 (`x₄ = 1/4 = xf`) is at the floor, so it is not. -/
theorem floor_split_P0261 :
    Pool.P0282.xf 1 16 1 < Pool.P0261.xr 1 16 1 1 ∧ ¬ (Pool.P0282.xf 1 16 1 < Pool.P0261.xr 1 16 1 4) := by
  refine ⟨?_, ?_⟩
  · rw [(Pool.P0282.Tests.thread1_16).1, Pool.P0282.Tests.xf_16]; norm_num
  · rw [(Pool.P0282.Tests.floor_thread_16).1]; exact lt_irrefl _

/-- `probeK1` at the test machine: `2·53·(1/106) = 1`. -/
theorem probeK1_inst : probeK1 (Pool.P0245.mTwin (mC 0) 1 (1 / 8) 1 1 1 1 (1 / 4) 2).P = 1 := by
  rw [probeK1_eq]
  show 2 * (∑ _j : Fin 1, ((53 : ℕ) : ℝ)) * ∑ _j : Fin 1, (1 / 106 : ℝ) = 1
  norm_num

open Classical in
/-- **`exp_goodTermP2_twin` instantiated** on `mTwin (mC 0) 1 (1/8) 1 1 1 1 (1/4) 2` (P0281's test machine with
rule margins `0`) at horizon `T = 2`, with every hypothesis discharged (`Λbar ≡ 0`, floor `xf = 0`). The conclusion is
stated explicitly, with `probeK1` evaluated (`= 1`, `probeK1_inst`). -/
theorem exp_goodTermP2_twin_inst (ℓ : Pool.P0001.LossSeq 2)
    (rc₀ : Pool.P0194.RC (Pool.P0245.mTwin (mC 0) 1 (1 / 8) 1 1 1 1 (1 / 4) 2).P) :
    ∑ arr, Pool.P0048.wtv (Pool.P0091.pC (Pool.P0245.mTwin (mC 0) 1 (1 / 8) 1 1 1 1 (1 / 4) 2).ps (Pool.P0245.mTwin (mC 0) 1 (1 / 8) 1 1 1 1 (1 / 4) 2).q) arr *
        Pool.P0258.goodTermP2 (Pool.P0245.mTwin (mC 0) 1 (1 / 8) 1 1 1 1 (1 / 4) 2).P (Pool.P0206.sh ℓ) (Pool.P0082.ωsC (Pool.P0245.mTwin (mC 0) 1 (1 / 8) 1 1 1 1 (1 / 4) 2).P.E 2 (Pool.P0245.mTwin (mC 0) 1 (1 / 8) 1 1 1 1 (1 / 4) 2).P.D (Pool.P0245.mTwin (mC 0) 1 (1 / 8) 1 1 1 1 (1 / 4) 2).Lf (Pool.P0245.mTwin (mC 0) 1 (1 / 8) 1 1 1 1 (1 / 4) 2).P.K arr)
          (Pool.P0082.φC 2 (Pool.P0245.mTwin (mC 0) 1 (1 / 8) 1 1 1 1 (1 / 4) 2).P.D (Pool.P0245.mTwin (mC 0) 1 (1 / 8) 1 1 1 1 (1 / 4) 2).Lf (Pool.P0245.mTwin (mC 0) 1 (1 / 8) 1 1 1 1 (1 / 4) 2).P.K arr) (by change 0 < (1 : ℕ); norm_num) (by change 0 < (2 : ℕ); norm_num)
          (fun r a => by
            change Pool.P0085.levTh 0 (fun _ => 1) r a + 1 < 2
            unfold Pool.P0085.levTh
            exact Nat.lt_of_le_of_lt (Nat.add_le_add_right (Pool.P0062.levPR_le _ _) 1) (by norm_num)) rc₀ 2 1
          (Pool.P0243.vOK (mC 0).P 1 1 1 1 1 (1 / 4) (Pool.P0225.ρStar 1 1 1 1 1 (1 / 4) (1 / 8)) (Pool.P0206.sh ℓ)
            (Pool.P0082.ωsC (Pool.P0245.mTwin (mC 0) 1 (1 / 8) 1 1 1 1 (1 / 4) 2).P.E 2 (Pool.P0245.mTwin (mC 0) 1 (1 / 8) 1 1 1 1 (1 / 4) 2).P.D (Pool.P0245.mTwin (mC 0) 1 (1 / 8) 1 1 1 1 (1 / 4) 2).Lf (Pool.P0245.mTwin (mC 0) 1 (1 / 8) 1 1 1 1 (1 / 4) 2).P.K arr) (Pool.P0082.φC 2 (Pool.P0245.mTwin (mC 0) 1 (1 / 8) 1 1 1 1 (1 / 4) 2).P.D (Pool.P0245.mTwin (mC 0) 1 (1 / 8) 1 1 1 1 (1 / 4) 2).Lf (Pool.P0245.mTwin (mC 0) 1 (1 / 8) 1 1 1 1 (1 / 4) 2).P.K arr)
            rc₀ 2 1)
          (Pool.P0243.ρOK 1 1 1 (1 / 4) (ι := Fin 2) 2 (1 / 8) 1 1) 0
          (Pool.P0243.rOK (mC 0).P 1 1 1 1 1 (1 / 4) (Pool.P0225.ρStar 1 1 1 1 1 (1 / 4) (1 / 8)) (Pool.P0206.sh ℓ)
            (Pool.P0082.ωsC (Pool.P0245.mTwin (mC 0) 1 (1 / 8) 1 1 1 1 (1 / 4) 2).P.E 2 (Pool.P0245.mTwin (mC 0) 1 (1 / 8) 1 1 1 1 (1 / 4) 2).P.D (Pool.P0245.mTwin (mC 0) 1 (1 / 8) 1 1 1 1 (1 / 4) 2).Lf (Pool.P0245.mTwin (mC 0) 1 (1 / 8) 1 1 1 1 (1 / 4) 2).P.K arr) (Pool.P0082.φC 2 (Pool.P0245.mTwin (mC 0) 1 (1 / 8) 1 1 1 1 (1 / 4) 2).P.D (Pool.P0245.mTwin (mC 0) 1 (1 / 8) 1 1 1 1 (1 / 4) 2).Lf (Pool.P0245.mTwin (mC 0) 1 (1 / 8) 1 1 1 1 (1 / 4) 2).P.K arr)
            rc₀ 2 (1 / 8) 1 1) 0 ≤
      probeK0 (Pool.P0245.mTwin (mC 0) 1 (1 / 8) 1 1 1 1 (1 / 4) 2).P 2 1 (1 / 106) 106 1 1 0 0 0 (fun _ => 0) (Pool.P0243.ρOK 1 1 1 (1 / 4) (ι := Fin 2) 2 (1 / 8) 1 1) 0 +
        1 * (2 * Pool.P0243.Cb 1 1 1 1 (1 / 4) (∑ j : Fin (mC 0).P.D, ((mC 0).P.sl j : ℝ)) 1) := by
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
  rw [probeK1_inst] at h
  exact_mod_cast h

end Pool.P0289.Tests
