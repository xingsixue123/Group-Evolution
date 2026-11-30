import Pool.P0116.Regret
import Pool.P0113.Tests

/-!
# Tests for the coin-law bridge and the regret assembly

On P0104's instance `prmEx` (copy type `Fin 4`, copy `c` enters at unit `c / 2`), horizon `NE = 4`:

* `σT_sample`, `σT_filter` (computed): the sampling bit of unit `1` of copy `0` is the day-`1` coin's sampling
  coordinate of copy `0`; the filter bit of the merge ending unit `2` (thread `1`, level `0`, iteration `0`, copy
  `3`) is a day-`3` coin coordinate.
* `sum_expLoss_instance` (positive control): every hypothesis of `sum_expLoss_le` holds on this instance.
* `Aid_nonneg_le_one`: the ideal learner's loss lies in `[0, 1]`.
-/

namespace Pool.P0116.Tests

open Pool.P0104 Pool.P0104.Tests Pool.P0113 Pool.P0113.Tests Pool.P0116

attribute [local instance] Pool.P0082.coinFintype

lemma σT_sample : σT prmEx 4 (Sum.inl 1, 0) = (1, Sum.inr 0) := rfl

lemma σT_filter :
    σT prmEx 4 (Sum.inr (2, ⟨1, by decide⟩, 0, ⟨0, by decide⟩), 3) =
      (3, Sum.inl (⟨1, by decide⟩, 0, ⟨0, by decide⟩, 3)) := rfl

lemma hEN_example : ∀ c : Fin 4, prmEx.E c < 4 := by decide

lemma sum_expLoss_instance (ℓs : Pool.P0001.LossSeq 2) :
    ∑ t ∈ Finset.range (4 + 1),
        (mach prmEx (ps := 1 / 2) (q := 1 / 4) (by norm_num) (by norm_num)).toQ.expLoss ℓs t ≤
      1 + ∑ ω' : Arr prmEx 4 → Bool, Pool.P0048.wtv (Pool.P0091.pC (1 / 2) (1 / 4)) ω' *
        (∑ a ∈ Finset.range 4, Aid prmEx 4 ℓs ω' a +
          (4 : ℕ) * (@ite ℝ (BadA prmEx 4 ℓs ω') (Classical.propDecidable _) 1 0)) :=
  sum_expLoss_le hyp_example hEN_example _ _ ℓs

lemma Aid_nonneg_le_one (ℓs : Pool.P0001.LossSeq 2) (ω' : Arr prmEx 4 → Bool) (a : ℕ) :
    0 ≤ Aid prmEx 4 ℓs ω' a ∧ Aid prmEx 4 ℓs ω' a ≤ 1 :=
  ⟨Aid_nonneg ℓs ω' a, Aid_le_one ℓs ω' a⟩

end Pool.P0116.Tests

/-! ### Positive control for the main theorem `regret_le`

A one-arm instance on which every hypothesis of `regret_le` is discharged (one thread, `Bt ≡ 1`, copy `c`
enters at unit `c`, the comparator copies are `cstar _ _ a = a`), so its hypothesis list is jointly
satisfiable. This shows non-vacuity only; it does not show the bound below the trivial `T`. -/

namespace Pool.P0116.Tests

open Pool.P0104 Pool.P0113 Pool.P0116

/-- One arm, four copies, one thread with epochs of length `1`, schedule `levTh 0`. -/
noncomputable def prm1 : Prm 1 (Fin 4) where
  E c := c.val
  thr0 _ := 0
  arm _ := 0
  D := 1
  Lv := 2
  Bt _ := 1
  lev := Pool.P0085.levTh 0 (fun _ => 1)
  θ := 4
  R := 1
  K := 5
  Lf := 0
  L := 2
  η := 1 / 2
  δ := 1 / 8
  Ns := 76
  TT := 4
  NN := 4
  MM := 20

lemma hyp_prm1 : Hyp prm1 4 where
  hD := by show 0 < 1; norm_num
  hLv := by show 0 < 2; norm_num
  hlev r a := by
    show Pool.P0062.levPR 0 _ + 1 < 2
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_right (Pool.P0062.levPR_le 0 _) 1) (by norm_num)
  hL := by show 4 ≤ 2 ^ 2; norm_num
  hTT := le_rfl
  hNN := le_rfl
  hMM := by show ((4 : ℕ) : ℝ) * ((1 / 2 : ℝ) * 1 / (1 / 8) + 1 / 2) ≤ ((20 : ℕ) : ℝ); norm_num
  hη := by show (0 : ℝ) ≤ 1 / 2; norm_num
  hδ := by show (0 : ℝ) < 1 / 8; norm_num

/-- **Non-vacuity of `regret_le`**: on `prm1` (with `ps = 1/2`, `q = 0`) every hypothesis holds, so the theorem
yields a regret bound for every loss sequence. -/
theorem regret_le_instance (ℓs : Pool.P0001.LossSeq 1) :
    ∃ b : ℝ, (mach prm1 (ps := 1 / 2) (q := 0) ⟨by norm_num, by norm_num⟩ ⟨le_rfl, by norm_num⟩).toQ.regret
      ℓs (4 + 1) ≤ b :=
  ⟨_, regret_le (p := prm1) (NE := 4) hyp_prm1 (fun c => c.isLt)
    ⟨by show 0 < 1; norm_num, fun _ => by show 0 < 1; norm_num, fun r hr => by
      exfalso; change r + 1 < 1 at hr; omega, rfl⟩
    (Lsch := 0) rfl (by show 0 + 2 ≤ 2; norm_num) (by show 0 ≤ 0; norm_num) (by show 1 ∣ 4; norm_num)
    (fun _ _ a => ⟨a % 4, Nat.mod_lt _ (by norm_num)⟩)
    (fun _ _ a _ _ ha => by show a % 4 = a; exact Nat.mod_eq_of_lt ha)
    (fun _ j _ hj _ _ => by show 0 = j; change j ≤ 1 - 1 at hj; omega)
    (fun i _ _ _ _ _ => Subsingleton.elim _ _)
    0 le_rfl (fun j hj => by exfalso; change j + 1 < 1 at hj; omega)
    (by norm_num) (by norm_num) le_rfl (by norm_num)
    (fun a b h => h) (by show (0 : ℝ) ≤ 4; norm_num) (by show 1 ≤ 1; norm_num)
    (by show (0 : ℝ) < 1 / 2; norm_num)
    (by show ((4 : ℕ) : ℝ) ≤ 2 ^ (1 - 1) * 4; norm_num) 16 4
    (by show 16 * ((1 : ℕ) : ℝ) ≤ 16; norm_num) (by show 4 * ((1 : ℕ) : ℝ) * ((4 : ℕ) : ℝ) ≤ 16; norm_num)
    (by show (0 : ℝ) * (Real.exp 1 - 1) ≤ 1 / (32 * ((1 : ℕ) : ℝ)); norm_num) 4 0
    (fun a r _ _ => by
      refine le_of_eq (Finset.sum_eq_zero fun F hF => ?_)
      have hF4 : F.card ≤ 4 := by
        have := Finset.card_le_univ F; simpa using this
      rw [ite_eq_right_iff.2 (fun h => absurd h (by omega)), mul_zero])
    16 (by norm_num)
    (by show (1 - 1 / (4 * ((1 : ℕ) : ℝ))) ^ 5 * (((16 : ℕ) : ℝ) + (((4 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) * ((2 : ℕ) : ℝ) *
          ((16 : ℕ) : ℝ))) ≤ ((16 : ℕ) : ℝ); norm_num)
    (by show 1 * 2 * (4 + 1 * 2 * 16) + 1 * 4 ≤ 76; norm_num) ℓs⟩

end Pool.P0116.Tests
