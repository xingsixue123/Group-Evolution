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
