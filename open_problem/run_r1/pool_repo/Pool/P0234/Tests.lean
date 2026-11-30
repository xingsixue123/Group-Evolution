import Pool.P0234.Absorb
import Pool.P0223.Tests
import Pool.P0201.Tests

/-! Tests for the absorption step on P0223's `parΛ` (one thread with one slot of weight `1/2`, `wE = 1/4`). -/

open Finset Pool.P0001 Pool.P0050 Pool.P0194 Pool.P0223.Tests

namespace Pool.P0234.Tests

theorem isLaw_parΛ : parΛ.IsLaw := Pool.P0203.Tests.isLaw_parL

/-- `absorb_le` instantiates on the instance (`wE = 1/4 > 0`) for every `κ ≥ 0`. -/
theorem absorb_instance (ℓ : LossSeq 2) (φ : ℕ → ℕ → ℕ → Fin parΛ.K → Fin 1 → Bool) (rc₀ : RC parΛ) (T : ℕ)
    (i : Fin 2) (κ : ℝ) (hκ : 0 ≤ κ) :
    Pool.P0234.algTerm parΛ ℓ (fun _ => true) φ rc₀ T i + κ * ∑ u ∈ range T, ∑ ω' : Fin u → RC parΛ,
        Pool.P0202.pw (wR parΛ) ω' * (bPol parΛ ℓ (Pool.P0210.extR parΛ rc₀ ω') u
          - aPol parΛ ℓ (fun _ => true) φ (Pool.P0210.extR parΛ rc₀ ω') u) ≤
      (1 - κ / parΛ.wE) * Pool.P0234.algTerm parΛ ℓ (fun _ => true) φ rc₀ T i +
        κ * regret (Pool.P0055.Sub parΛ.AB.toMachine parΛ.wB isLaw_parΛ.1 (Pool.P0202.wB_le_one parΛ isLaw_parΛ))
          ℓ T :=
  Pool.P0234.absorb_le parΛ ℓ (fun _ => true) φ rc₀ isLaw_parΛ (by norm_num) (by norm_num) T i κ hκ

/-- **Caveat (informative):** the absorbed coefficient `1 − κ/wE` is NEGATIVE on this instance, where
`κ = (Σ_j sl_j)(Σ_j x_j) = 1/2 > wE = 1/4`; the absorbed bound is useful only when `κ ≤ wE`. -/
theorem coef_neg_parΛ :
    1 - ((∑ j : Fin parΛ.D, (parΛ.sl j : ℝ)) * ∑ j : Fin parΛ.D, parΛ.xr j) / parΛ.wE < 0 := by
  norm_num [parΛ, Pool.P0203.Tests.parL, Pool.P0194.Tests.par]

end Pool.P0234.Tests

/-! ### A machine instance in the informative regime `κ ≤ wE` -/

namespace Pool.P0234.Tests

open Pool.P0201

/-- P0201's test instance (`Lv = 2`, one thread with one slot, margin `1`) with `wE = 5/8` and slot rate `1/8`
(`wB = 1/4` unchanged, `cB = 4`): the round kinds still form a law, and `κ = 1·(1/8) ≤ wE = 5/8`. -/
noncomputable abbrev parK : ParD 2 (Fin 1) :=
  { Pool.P0201.Tests.par 1 with wE := 5 / 8, xr := fun _ => 1 / 8 }

theorem isLaw_parK : parK.IsLaw :=
  ⟨by norm_num, by norm_num, fun _ => by norm_num, by simp [Fintype.sum_sigma]; norm_num⟩

theorem layOK_parK : Pool.P0191.LayOK parK.sl parK.lay where
  one j V x _ hx := by
    have hx0 : x = 0 := Subsingleton.elim _ _
    subst hx0
    simp [parK, Pool.P0201.Tests.par, hx]
  mem j V k y h := parK.lay_mem j V k y h

/-- **Informative regime (positive control):** on `parK` the absorbed coefficient is `1 − κ/wE = 4/5 ∈ [0, 1]`. -/
theorem coef_parK :
    1 - ((∑ j : Fin parK.D, (parK.sl j : ℝ)) * ∑ j : Fin parK.D, parK.xr j) / parK.wE = 4 / 5 := by
  norm_num [parK, Pool.P0201.Tests.par]

/-- P0194's round-kind weights of `parK` as a law. -/
noncomputable def κK : PMF (Kd parK) :=
  PMF.ofFintype (fun κ => ENNReal.ofReal (wK parK κ)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun κ _ => by
      rcases κ with _ | _ | _ <;> simp [wK] <;> norm_num)]
    rw [← ENNReal.ofReal_one]
    congr 1
    simp [Fintype.sum_option, wK]
    norm_num)

/-- The machine parameters on `parK` (`kx = 8`, so `kx·x = 1`). -/
noncomputable abbrev mpK : MPar 2 (Fin 1) where
  P := parK
  kx _ := 8
  κl := κK
  Lf := 0
  Ns := 2
  TT := 10
  TB := 10
  Tc := 10
  ps := 1 / 2
  q := 1 / 2
  hps := by norm_num
  hq := by norm_num
  fA := inferInstance
  nN := ⟨by norm_num⟩

/-- `MPar.Intended` holds for one process round (`1·(8 + 1) ≤ TT = 10`), with `lev + 1 < Lv` (`Lv = 2`). -/
theorem intended_mpK : mpK.Intended 1 where
  kx_pos _ := by norm_num
  kx_xr _ := by norm_num
  κl_eq κ := by
    show (ENNReal.ofReal (wK parK κ)).toReal = _
    rw [ENNReal.toReal_ofReal]
    rcases κ with _ | _ | _ <;> simp [wK] <;> norm_num
  hD := by norm_num
  hLv := by norm_num
  hlev _ _ := by norm_num
  hLf _ _ := le_rfl
  hTc := by norm_num
  hTB := by norm_num
  hTT _ := by norm_num

/-- **Joint satisfiability of `regret_le_absorbed` in the informative regime:** every hypothesis is discharged on
`mpK` (`T = 1`, `L = 1`, `v = 0`, `ρ₀ = c = 0`, zero slack), where the absorbed coefficient is `4/5`. -/
example (ℓ : LossSeq 2) (ω₀ : Yc mpK × Zc mpK) (rc₀ : RC mpK.P) :=
  regret_le_absorbed (m := mpK) (T := 1) intended_mpK isLaw_parK (by norm_num) ℓ ω₀ rc₀ (by norm_num) (by norm_num)
    (fun _ _ => by norm_num) le_rfl (L := 1) one_pos (by norm_num) layOK_parK (fun _ => by norm_num)
    (fun _ => by norm_num) (fun i j _ => le_of_eq (by congr 1)) (by norm_num) (fun _ _ => by norm_num)
    (by norm_num) (fun _ => 0) 0 0 (fun _ => le_rfl) le_rfl le_rfl (fun _ _ => 0)

end Pool.P0234.Tests
