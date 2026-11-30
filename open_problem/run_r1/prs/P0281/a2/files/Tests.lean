import Pool.P0281.TwinArr
import Pool.P0207.Tests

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

/-! ## A full instance of `algT_arr_twin`

P0207's `parBig` (horizon `T = 2`, one thread, entry-order layout, schedule `levTh 0`) with its rule margins
replaced by a constant `C` (`parC C`), as the process of an `MPar` (`mC C`, `ps = 1`, `q = 0`). P0281's theorem is
applied with EVERY hypothesis discharged (`have h := …`; the conclusion `True` only records that the application
type-checks), for `C = c0`, P0268's per-thread bound `ΛP 0 (lenOf 0)` of the capped margins (`ΛPc_le`). The margin
link `hΛ'` holds because `ΛPc` does not read the process margins. `parBig`'s own margins (`−1`) would fail it. -/

open Pool.P0207.Tests2

/-- `parBig` with constant rule margins `C`. -/
noncomputable abbrev parC (C : ℝ) : Pool.P0194.ParD 2 (Fin 2) := { parBig with Λ := fun _ _ => C }

/-- The machine parameters on `parC C`. -/
noncomputable abbrev mC (C : ℝ) : Pool.P0201.MPar 2 (Fin 2) :=
  { P := parC C, kx := fun _ => 106, κl := PMF.pure none, Lf := 0, Ns := 2, TT := 1000, TB := 10, Tc := 10,
    ps := 1, q := 0, hps := by norm_num, hq := by norm_num, fA := inferInstance, nN := ⟨by norm_num⟩ }

/-- The self-rounding perturbation at `η = L = N = G = γ = 1`, `wE = 1/4`, `ε = 1/8`. -/
noncomputable abbrev ρS : Pool.P0212.AState (Fin 2) → Finset (Fin 2) → Option (Fin 2) → Bool → ℝ :=
  Pool.P0225.ρStar 1 1 1 1 1 (1 / 4) (1 / 8)

/-- P0268's per-thread bound of the capped margins at thread 0 (age cap `lenOf 0 = T = 2`). -/
noncomputable abbrev c0 : ℝ :=
  Pool.P0250.ΛP (parC 0) 1 1 1 1 1 (1 / 4) ρS 2 (1 / 8) 1 1 1 1 1 (1 / 106) 106 1 1 0 0 0
    (Pool.P0238.lenOf 0 2 (Pool.P0225.withAlgG (parC 0) 1 1 1 1 1 (1 / 4) ρS).Bt 0)

open Classical in
/-- **`algT_arr_twin` instantiated** on `mTwin (mC c0) 1 (1/8) 1 1 1 1 (1/4) 2` with `T = 2`: every hypothesis
discharged. -/
theorem algT_arr_twin_inst (ℓ : Pool.P0001.LossSeq 2)
    (rc₀ : Pool.P0194.RC (Pool.P0245.mTwin (mC c0) 1 (1 / 8) 1 1 1 1 (1 / 4) 2).P) : True := by
  have hA : (0 : ℝ) ≤ Pool.P0226.αT (ι := Fin 2) 1 1 2 (1 / 8) :=
    Pool.P0226.αT_nonneg (ι := Fin 2) 1 1 2 (by norm_num) (by norm_num)
  have h := algT_arr_twin (mC c0) 1 (1 / 8) 1 1 1 1 (1 / 4) 2 ℓ 2 rc₀ 0 (fun _ => le_rfl) (by norm_num)
    parBig_isLaw (by norm_num [Pool.P0225.withAlgG]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl
    (by norm_num) (by norm_num [Pool.P0225.withAlgG])
    (Ls := 1) (Lb := 1) (Lc := 1) (Lt := 1) (κ := 1) (xmin := 1 / 106) (M := 106) (ρ := 1) (nn := 1) (TT := 0) (Θ := 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ => show (1 / 106 : ℝ) ≤ 1 / 106 from le_rfl) (by norm_num) le_rfl (by norm_num) (by norm_num)
    (fun _ => by norm_num [Pool.P0225.withAlgG])
    (fun i _ => by norm_num [Pool.P0225.withAlgG])
    (show (1 : ℝ) / Pool.P0191.xrN (fun _ : Fin 1 => (1 / 106 : ℝ)) 0 ≤ 106 by
      simp [Pool.P0191.xrN])
    (fun i hi => by
      have : ¬ i < 1 := by omega
      simp [Pool.P0225.withAlgG, Pool.P0191.xrN, this])
    (fun _ => by norm_num [Pool.P0225.withAlgG]) rfl (by norm_num [Pool.P0225.withAlgG])
    (by norm_num [Pool.P0225.withAlgG]) parBig_bt (by norm_num [Pool.P0225.withAlgG])
    (fun _ a => ⟨a % 2, Nat.mod_lt _ (by norm_num)⟩)
    (fun _ a _ _ ha => by show a % 2 = a; exact Nat.mod_eq_of_lt ha)
    (fun _ a hj _ _ => by show 0 = _; simp [Pool.P0225.withAlgG] at hj; omega)
    0 (fun _ _ _ _ _ => rfl)
    (fun c u => by
      have hle := Pool.P0268.ΛPc_le (parC c0) 1 1 1 1 1 (1 / 4) ρS 2 (δ := 1 / 8) (Ls := 1) (Lb := 1) (Lc := 1)
        (Lt := 1) (κ := 1) (xmin := 1 / 106) (M := 106) (ρ := 1) (nn := 1) (TT := 0) (Θ := 0) 0
        (min (Pool.P0065.curT (Pool.P0236.PG (mC c0).P 1 (1 / 8) 1 1 1 1 (1 / 4)).E
          (Pool.P0236.PG (mC c0).P 1 (1 / 8) 1 1 1 1 (1 / 4)).thr0 1 (fun _ => 1) c (u + 1)) 0)
        (u + 1 - c.val) (by norm_num [Pool.P0225.withAlgG]) (by norm_num) (by norm_num) (by norm_num)
      have h0 : min (Pool.P0065.curT (Pool.P0236.PG (mC c0).P 1 (1 / 8) 1 1 1 1 (1 / 4)).E
          (Pool.P0236.PG (mC c0).P 1 (1 / 8) 1 1 1 1 (1 / 4)).thr0 1 (fun _ => 1) c (u + 1)) 0 = 0 := Nat.min_zero _
      have hD1 : (Pool.P0236.PG (mC c0).P 1 (1 / 8) 1 1 1 1 (1 / 4)).D - 1 = 0 := rfl
      rw [h0] at hle
      rw [hD1, Nat.min_zero]
      exact hle)
    (by norm_num)
    (by
      unfold Pool.P0250.AP Pool.P0250.BP
      have : (0 : ℝ) ≤ (1 + 1) * (2 * 1 / (1 / 106) + 2 * √(1 * (0 * (1 * 0 / 1)))) := by positivity
      have : (0 : ℝ) ≤ (1 + 1) * (2 * √(1 * 106)) := by positivity
      norm_num [Pool.P0225.withAlgG] at *
      nlinarith [hA, Real.sqrt_nonneg 106])
    (by exact Pool.P0191.layOK_sort _) (fun _ => show (0 : ℝ) < 1 / 106 by norm_num)
    (fun _ => show (1 / 106 : ℝ) ≤ 1 by norm_num)
    (by norm_num [Pool.P0225.withAlgG]) (by norm_num) (by norm_num) le_rfl
    (Ld := 0) rfl (by norm_num [Pool.P0225.withAlgG]) le_rfl
    (by norm_num) le_rfl le_rfl (by norm_num)
    (fun a b h => by simpa [Pool.P0225.withAlgG] using h) (by norm_num)
    (by norm_num [Pool.P0225.withAlgG]) 16 0 (by norm_num [Pool.P0225.withAlgG]) (by norm_num [Pool.P0225.withAlgG])
    (by norm_num [Pool.P0225.withAlgG]) 2 0 (fun a r _ _ => by
      refine le_of_eq (Finset.sum_eq_zero fun F _ => ?_)
      have hF : F.card ≤ 2 := by
        have := Finset.card_le_univ F; simpa using this
      rw [ite_eq_right_iff.2 (fun h => absurd h (by omega)), mul_zero])
    16 (by norm_num [Pool.P0225.withAlgG]) (by norm_num [Pool.P0225.withAlgG])
    (fun _ => by show _ ≤ ((53 : ℕ) : ℝ); norm_num [Pool.P0225.withAlgG])
    le_rfl _ (le_max_left 0 _) (fun _ => False)
    (fun j hj1 hjD _ => by simp [Pool.P0225.withAlgG] at hjD; omega)
    (le_max_right _ _) le_rfl
  trivial

end Pool.P0281.Tests
