import Pool.P0263.AbsorbSplit
import Pool.P0263.FineTotal
import Pool.P0234.Tests
import Pool.P0223.Tests
import Pool.P0244.Params
import Pool.P0238.Tests

/-! Tests for the split machine-level bound and the fine-thread counts. -/

open Finset Pool.P0001 Pool.P0050 Pool.P0194 Pool.P0201 Pool.P0234.Tests Pool.P0065 Pool.P0176

namespace Pool.P0263.Tests

attribute [local instance] Pool.P0082.coinFintype

/-- **Joint satisfiability of `regret_le_absorbedS`** on P0234's informative instance `mpK` (`T = 1`, `L = 1`) with
a path-dependent budget, zero copy budgets and every thread fine: every hypothesis is discharged. -/
example (ℓ : LossSeq 2) (ω₀ : Yc mpK × Zc mpK) (rc₀ : RC mpK.P) :=
  Pool.P0263.regret_le_absorbedS (m := mpK) (T := 1) intended_mpK isLaw_parK (by norm_num) ℓ ω₀ rc₀
    (by norm_num) (by norm_num) (fun _ _ => by norm_num) le_rfl (L := 1) one_pos (by norm_num) layOK_parK
    (fun _ => by norm_num) (fun _ => by norm_num) (fun i j _ => le_of_eq (by congr 1)) (by norm_num)
    (fun _ _ => by norm_num) (by norm_num) (fun _ ω u => (((ω u).2.1 : ℕ) : ℝ)) 0 0
    (fun _ _ _ => Nat.cast_nonneg _) le_rfl le_rfl (fun _ _ _ _ => 0) (fun _ => True)

/-- `BtHyp` for P0223's two-thread instance `par2` (epochs `2, 1`). -/
theorem btHyp_par2 : BtHyp Pool.P0223.Tests.par2.D Pool.P0223.Tests.par2.Bt where
  hD := by norm_num [Pool.P0223.Tests.par2]
  pos r := by show 0 < (if r = 0 then 2 else 1 : ℕ); split_ifs <;> norm_num
  dvd r hr := by
    have : r = 0 := by
      have : r + 1 < 2 := hr
      omega
    subst this
    show (if 0 + 1 = 0 then 2 else 1 : ℕ) ∣ (if 0 = 0 then 2 else 1 : ℕ)
    norm_num
  last := by show (if 2 - 1 = 0 then 2 else 1 : ℕ) = 1; norm_num

/-- **Restart count on `par2`** (`T = 4`, thread `0`): `#{t < 4 : canonT t = 0} ≤ 4/2 + 1 = 3`; the restarts of thread
`0` are the even rounds `0, 2` (`canonT_two`). -/
example : ((range 4).filter (fun t => canonT Pool.P0223.Tests.par2.D Pool.P0223.Tests.par2.Bt t = 0)).card ≤ 3 :=
  Pool.P0263.card_canonT_le btHyp_par2 4 0

/-- **Halving sum on P0244's epochs** (`T = 16`: `Dp = 5`, epochs `32, 16, …, 1`): the epochs of threads `1, …, 4`
sum to `16 + 8 + 4 + 2 = 30 ≤ 2·Bt 1 = 32`. -/
theorem sum_Bt_P0244 :
    ∑ k ∈ Finset.Icc (1 + 1) 5, Pool.P0244.Bt 16 (k - 1) ≤ 2 * Pool.P0244.Bt 16 1 :=
  Pool.P0263.sum_Bt_le 1 5 (fun k hk => by
    unfold Pool.P0244.Bt
    have hD : Pool.P0244.Dp 16 = 5 := by decide
    rw [hD]
    have : 5 - k = (5 - (k + 1)) + 1 := by omega
    rw [this, pow_succ]
    omega)

/-- **`fine_total_le` instantiates on `par2`** (`T` arbitrary, `Θn = 1`, thread `1` fine): every hypothesis is
discharged jointly — `LayOK` (`layOK_par2`), Fits at every round (P0238's `fits_par2`), nonnegative rates, `BtHyp`
(`btHyp_par2`), halving below `Θn = 1` (vacuous: no `k` with `k + 2 ≤ 1`) and entry threads `≤ 1` (`thr0 ≡ 1`). -/
example (ℓ : LossSeq 2) (φ : ℕ → ℕ → ℕ → Fin Pool.P0223.Tests.par2.K → Fin 1 → Bool)
    (ω : ℕ → RC Pool.P0223.Tests.par2) (T : ℕ) :=
  Pool.P0263.fine_total_le Pool.P0223.Tests.par2 ℓ (fun _ => true) φ Pool.P0223.Tests.params_par2.1
    Pool.P0223.Tests.params_par2.2.1 Pool.P0223.Tests.params_par2.2.2.1 ω T Pool.P0223.Tests.layOK_par2
    (fun _ _ => Pool.P0238.Tests.fits_par2 _) (fun j => (Pool.P0223.Tests.rates_jump.1 j).le) btHyp_par2 1
    (fun k hk => absurd hk (by omega)) (fun _ => le_rfl) (fun j => j = 1)

/-- **Negative control: halving is needed.** With constant epochs `1`, the sum over threads `1, 2, 3` is `3 > 2·1`. -/
theorem no_halving : ¬ (∑ k ∈ Finset.Icc (0 + 1) 3, (fun _ : ℕ => (1 : ℕ)) (k - 1) ≤ 2 * 1) := by
  decide

end Pool.P0263.Tests
