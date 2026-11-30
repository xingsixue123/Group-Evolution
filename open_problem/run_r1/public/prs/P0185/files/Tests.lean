import Pool.P0185.DZCount
import Pool.P0082.Tests

namespace Pool.P0185.Tests

open Pool.P0065 Pool.P0082 Pool.P0176

/-- The round weights of a one-thread, one-slot instance (rate `1/2`, non-slot rounds `1/2`) sum to `1`. -/
theorem wRT_sum_half : ∑ r : RT 1 (fun _ => 1), wRT (fun _ => 1) (fun _ => (1 : ℝ) / 2) (1 / 2) r = 1 := by
  rw [Fintype.sum_option, Fintype.sum_sigma]
  simp [wRT]
  norm_num

/-- **Joint-satisfiability check for `count_bad_DZ`** (an instantiation, not evidence that the bound is informative:
here its right-hand side exceeds the trivial bound `D·NE = 2`) on P0119's test instance (`ι = Fin 2`, `D = 1`, `Lv = 2`, `NE = 2`,
fair coins), with one slot of rate `1/2`, one round per unit, and arbitrary losses, fake increment and retirement
rule. -/
example (θ : ℝ) (R K Lt S : ℕ) (Bm : ℝ) (ℓr : ℕ → Fin 2 → ℝ) (rh : ℕ → Fin 2 → (ℕ → ℝ) → Bool) :=
  count_bad_DZ (ι := Fin 2) (NE := 2) (Lt := Lt) (fun i => i.val) (fun _ => 0) θ R K 1 2 (fun _ => 1)
    (fun _ _ => 0) (fun _ => 1) 1 Bm (fun _ => (1 : ℝ) / 2) ℓr rh (1 / 2) (by norm_num) (fun _ => by norm_num)
    (sum_wU_one _ _ _ _ wRT_sum_half)
    ⟨by norm_num, fun _ => by norm_num, fun r hr => by omega, rfl⟩ (by norm_num) (fun _ _ => by norm_num)
    (fun _ a => ⟨a % 2, Nat.mod_lt _ (by norm_num)⟩)
    (fun j a _ _ ha => by simp [Nat.mod_eq_of_lt ha])
    (fun j a hj _ _ => show 0 = j by omega)
    (fun _ => (1 : ℝ) / 2) (fun _ => by norm_num) (fun _ => by norm_num)
    (((1 : ℝ) / 2) ^ Fintype.card (SlotC 2 1 Lt K × Fin 2)) (by positivity)
    (pow_le_one₀ (by norm_num) (by norm_num))
    (fun j a h => Pool.P0082.Tests.piS_half_ge _ _) S

/-- Negative control: a thread with no slot leaves no run good before a positive horizon. -/
example {ι : Type} [LinearOrder ι] [Fintype ι] (E thr0 : ι → ℕ) (θ : ℝ) (R K Lv : ℕ) (Bt : ℕ → ℕ)
    (lev : ℕ → ℕ → ℕ) (B : ℕ) (Bm : ℝ) (xr : Fin 1 → ℝ) (ℓr : ℕ → ι → ℝ) (rh : ℕ → ι → (ℕ → ℝ) → Bool)
    (T S : ℕ) (hT : 0 < T) (ωs : ι → Bool) (φ : ℕ → ℕ → ℕ → Fin K → ι → Bool) (y : ℕ → Fin B → RT 1 (fun _ => 0)) :
    ¬ GoodAD E thr0 θ R K 1 Lv Bt lev (fun _ => 0) B Bm xr ℓr rh T S ωs φ y := fun h => by
  have := h.1 0 hT 0; simp only at this; omega

end Pool.P0185.Tests

namespace Pool.P0185.Tests2

open Pool.P0065 Pool.P0082 Pool.P0176

theorem wRT_sum_53 : ∑ r : RT 1 (fun _ => 53), wRT (fun _ => 53) (fun _ => (1 : ℝ) / 106) (1 / 2) r = 1 := by
  rw [Fintype.sum_option, Fintype.sum_sigma]
  simp [wRT]
  norm_num

/-- **Joint-satisfiability check for `count_bad_DZ_closed`** (an instantiation only: with `ps = 1` every copy is
sampled, so the counted set is empty and the inequality holds trivially; the right-hand side also exceeds `D·NE`) on P0126's test instance (`ι = Fin 2`, `NE = 2`, `D = 1`, `Lv = 2`,
`Ld = Lt = 0`, `K = 20`, `R = 1`, `s0 = 2`, `S' = 16`, `M0 = 16`, `ps = 1`, `q = 0`, `δs = 0`), with one thread of
`53` slots at rate `1/106`, one round per unit (`θ = 212`), zero fake increment and any losses in `[0, 1]` and
retirement rule. -/
example (ℓr : ℕ → Fin 2 → ℝ) (hℓ0 : ∀ u x, 0 ≤ ℓr u x) (hℓ1 : ∀ u x, ℓr u x ≤ 1)
    (rh : ℕ → Fin 2 → (ℕ → ℝ) → Bool) :=
  count_bad_DZ_closed (ι := Fin 2) (fun c => c.val) (fun _ => 0) 212 1 20 1 2 (fun _ => 1) (fun _ => 53) 1 0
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
    16 (by norm_num) (by norm_num) (fun _ => by norm_num)

end Pool.P0185.Tests2
