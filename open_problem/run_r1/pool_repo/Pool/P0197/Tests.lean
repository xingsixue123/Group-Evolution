import Pool.P0197.Bridge
import Pool.P0185.Tests
import Pool.P0168.Tests

/-!
# Tests for the bridge from P0186's walk bound to P0185's bad count
-/

namespace Pool.P0197.Tests

open Pool.P0065 Pool.P0082 Pool.P0176 Pool.P0185 Pool.P0185.Tests2 Pool.P0197

/-- **Composition with P0185's closed-form count** on P0185's second test instance (`ι = Fin 2`, `NE = 2`, `D = 1`,
`Lv = 2`, one thread of `53` slots at rate `1/106`, one round per unit, `ps = 1`, `q = 0`): `exp_walkRHS_DZ` applies
with `Kb` = P0185's closed-form bound (`count_bad_DZ_closed`), `a ≡ 1`, `c = M = 1`. -/
example (ℓr : ℕ → Fin 2 → ℝ) (hℓ0 : ∀ u x, 0 ≤ ℓr u x) (hℓ1 : ∀ u x, ℓr u x ≤ 1)
    (rh : ℕ → Fin 2 → (ℕ → ℝ) → Bool) :=
  exp_walkRHS_DZ (ι := Fin 2) (D := 1) 2 (fun _ => 53) 1 0 (fun _ => (1 : ℝ) / 106) ℓr rh (fun c => c.val) (fun _ => 0) 212 1
    20 (fun _ => 1) (Pool.P0085.levTh 0 (fun _ => 1)) (NE := 2) (Lt := 0) (1 / 2) (by norm_num)
    (fun _ => by norm_num) (sum_wU_one _ _ _ _ wRT_sum_53)
    (fun _ a => ⟨a % 2, Nat.mod_lt _ (by norm_num)⟩)
    (fun _ a _ _ ha => by show a % 2 = a; exact Nat.mod_eq_of_lt ha) (by norm_num)
    (Pool.P0091.pC 1 0)
    (fun x => by rcases x with ⟨s, c⟩; cases s <;> simp [Pool.P0091.pC, Pool.P0073.qOfT])
    (fun x => by rcases x with ⟨s, c⟩; cases s <;> simp [Pool.P0091.pC, Pool.P0073.qOfT])
    (fun _ => 1) 1 1 _ (by norm_num) (fun j h1 h2 => by omega) le_rfl
    (count_bad_DZ_closed (ι := Fin 2) (fun c => c.val) (fun _ => 0) 212 1 20 1 2 (fun _ => 1) (fun _ => 53) 1 0
      (fun _ => (1 : ℝ) / 106) ℓr rh (1 / 2) (NE := 2) (Lt := 0) (by norm_num) (fun _ => by norm_num) wRT_sum_53
      ⟨by norm_num, fun _ => by norm_num, fun r hr => by omega, rfl⟩ (Ld := 0) (by norm_num) le_rfl
      (fun _ a => ⟨a % 2, Nat.mod_lt _ (by norm_num)⟩)
      (fun _ a _ _ ha => by show a % 2 = a; exact Nat.mod_eq_of_lt ha)
      (fun _ a hj _ _ => by show 0 = _; omega)
      (by norm_num) le_rfl le_rfl (by norm_num) (fun a b h => by simpa using h) (xmin := 1 / 106) (by norm_num)
      (fun _ => le_rfl) hℓ0 hℓ1 le_rfl (by norm_num) le_rfl (by norm_num) 16 0 (by norm_num) (by norm_num)
      (by norm_num) 2 0
      (fun a r _ _ => by
        refine le_of_eq (Finset.sum_eq_zero fun F _ => ?_)
        have hF : F.card ≤ 2 := by
          have := Finset.card_le_univ F; simpa using this
        rw [ite_eq_right_iff.2 (fun h => absurd h (by omega)), mul_zero])
      16 (by norm_num) (by norm_num) (fun _ => by norm_num))

/-- **Control: a sampled copy is never a mixed bad epoch start** (so `nBadB_le` only counts unsampled copies): at
horizon `0`, P0168's forced outcome of a sampled copy is `bad` while its mixed outcome is not. -/
theorem sampled_mixed_not_bad {ι : Type*} [LinearOrder ι] [Fintype ι] (E thr0 : ι → ℕ) (θ : ℝ) (R K D Lv : ℕ)
    (Bt : ℕ → ℕ) (lev : ℕ → ℕ → ℕ)
    (upd : ℕ → (ℕ → ℕ → Finset ι) → (ι → ℕ → ℝ) → Finset ι → (ι → ℝ) × Finset ι) (aux0 : Finset ι)
    (U : ι → ℕ → (ℕ → ℕ → Finset ι) → (ι → ℕ → ℝ) → Finset ι → (ι → ℝ) × Finset ι) (A0 : ι → Finset ι)
    (ωs : ι → Bool) (φ : ℕ → ℕ → ℕ → Fin K → ι → Bool) (c : ι) (hs : ωs c = true) :
    Pool.P0168.outZ E thr0 θ R K D Lv Bt lev (U c) (A0 c) (D - 1) 0 ωs φ c = .bad ∧
      Pool.P0186.outMix E thr0 θ R K D Lv Bt lev upd aux0 U A0 (D - 1) 0 ωs φ c ≠ .bad := by
  refine ⟨Pool.P0168.Tests.outZ_bad_T0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _, ?_⟩
  unfold Pool.P0186.outMix
  rw [if_pos hs]
  exact outA_ne_bad

end Pool.P0197.Tests

namespace Pool.P0197.Tests3

open Pool.P0135 Pool.P0197

/-- A two-level instance: `Bt 0 = 2`, `Bt 1 = 1`, `T = 4`, every epoch start bad. -/
def Bt2 : ℕ → ℕ := fun j => if j = 0 then 2 else 1

def tBad : ℕ → ℕ → Out := fun _ _ => .bad

theorem nBad0 : nBadB 4 Bt2 tBad 0 = 2 := by decide
theorem nBad1 : nBadB 4 Bt2 tBad 1 = 4 := by decide

/-- **Multi-level positive control for `walkRHS_le`** (`D = 2`, nonzero bad counts at both levels): with `a ≡ 1`,
`c = 1`, `M = 2` (level weight `Bt 0·a 1 = 2`), the right-hand side of `run_bound_mix` is `4 + 2·2 + 4 = 12` and the
bound is `4 + 2·(2 + 4) = 16`. -/
theorem multi_level :
    (4 : ℝ) * 1 + ∑ j ∈ Finset.Ico 1 2, (Bt2 (j - 1) : ℝ) * (nBadB 4 Bt2 tBad (j - 1) : ℝ) * 1 +
        (nBadB 4 Bt2 tBad (2 - 1) : ℝ) * 1 = 12 ∧
    (4 : ℝ) * 1 + ∑ j ∈ Finset.Ico 1 2, (Bt2 (j - 1) : ℝ) * (nBadB 4 Bt2 tBad (j - 1) : ℝ) * 1 +
        (nBadB 4 Bt2 tBad (2 - 1) : ℝ) * 1 ≤
      4 * 1 + 2 * ∑ j ∈ Finset.range 2, (nBadB 4 Bt2 tBad j : ℝ) := by
  refine ⟨?_, walkRHS_le (D := 2) (T := 4) (Bt := Bt2) tBad (fun _ => 1) 1 2 (by norm_num)
    (fun j h1 h2 => by
      have : j = 1 := by omega
      subst this; norm_num [Bt2]) (by norm_num) (by norm_num)⟩
  simp [Finset.sum_range_succ, nBad0, nBad1, Bt2]
  norm_num

/-- **Negative control for the level-weight hypothesis**: with `M = 1` below the level weight `Bt 0·a 1 = 2` (all
other hypotheses of `walkRHS_le` hold), the conclusion fails: `12 > 4 + 1·(2 + 4) = 10`. -/
theorem weight_needed :
    ¬ ((4 : ℝ) * 1 + ∑ j ∈ Finset.Ico 1 2, (Bt2 (j - 1) : ℝ) * (nBadB 4 Bt2 tBad (j - 1) : ℝ) * 1 +
        (nBadB 4 Bt2 tBad (2 - 1) : ℝ) * 1 ≤
      4 * 1 + 1 * ∑ j ∈ Finset.range 2, (nBadB 4 Bt2 tBad j : ℝ)) := by
  simp [Finset.sum_range_succ, nBad0, nBad1, Bt2]
  norm_num

end Pool.P0197.Tests3
