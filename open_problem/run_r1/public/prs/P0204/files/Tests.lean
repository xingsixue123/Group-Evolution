import Pool.P0204.Conc
import Pool.P0189.Tests

open Finset Pool.P0001 Pool.P0050 Pool.P0181

/-!
# Tests for P0204
`parT`: one copy, a member slot (position 0) and a BASE position (position 1), `Lw = 1`, `cB = 2`. All hypotheses of
`probe_expect_le` hold and the layout places every member set, so its fit term is `0`; at `T = 10000`, `L = 40` the
bound is below the trivial `S·T` (`probe_expect_parT_nontrivial`).
Negative controls: an overflowing set is not placed by the capped layout (`not_places_overflow`); with `cB = 1`,
`qB·cB = 1/2 ≠ 1` (`hqc_fails`, B̂ biased).
-/

namespace Pool.P0204.Tests
/-- Copy `0` at slot `0` when it is a member. -/
def occT (V : Finset (Fin 1)) (y : Fin 2) : Option (Fin 1) := if y = 0 ∧ (0 : Fin 1) ∈ V then some 0 else none
/-- One copy, a member slot (position 0) and a BASE position (position 1). -/
noncomputable abbrev parT (cB : ℝ) : Par 2 (Fin 1) where
  E _ := 0
  thr0 _ := 0
  θ := 0
  R := 1
  K := 1
  D := 1
  Lv := 2
  Bt _ := 1
  lev _ _ := 0
  S := 2
  N := 1
  occ := occT
  arm _ := 0
  Lw _ _ := 1
  isSlot y := decide (y = 0)
  isBase y := decide (y = 1)
  cB := cB
  Bmin := 1
  Λ _ _ := 0
  AB := Pool.P0189.Tests.flip
  σA := Unit
  sA0 := ()
  draw _ _ _ := none
  updA _ _ _ _ _ := ()
  occ_slot V y x h := by
    unfold occT at h; split_ifs at h with h1; simp [h1.1]
  occ_mem V y x h := by
    unfold occT at h; split_ifs at h with h1; cases h; exact h1.2
  slot_base y h := by simp at h; simp [h]
  draw_mem _ _ _ _ h := by simp at h
theorem qB_parT (cB : ℝ) : Pool.P0189.qB (parT cB) = 1 / 2 := by
  unfold Pool.P0189.qB
  simp [Finset.filter_eq']
theorem hqc_parT : Pool.P0189.qB (parT 2) * (parT 2).cB = 1 := by
  rw [qB_parT]; norm_num
/-- Negative control: with `cB = 1`, `B̂` is biased (`qB·cB = 1/2`). -/
theorem hqc_fails : Pool.P0189.qB (parT 1) * (parT 1).cB ≠ 1 := by
  rw [qB_parT]; norm_num
theorem hlev_parT : ∀ r a, (parT 2).lev r a + 1 < (parT 2).Lv := by intro r a; simp
/-- The layout places every member set of the one-copy instance. -/
theorem places_occT (V : Finset (Fin 1)) : Places (occT V) V := by
  refine ⟨fun y y' x hy hy' => ?_, fun x => ?_⟩
  · unfold occT at hy hy'
    split_ifs at hy hy' with h1 h2
    rw [h1.1, h2.1]
  · have hx : x = 0 := Subsingleton.elim _ _
    subst hx
    constructor
    · rintro ⟨y, hy⟩; unfold occT at hy; split_ifs at hy with h1; exact h1.2
    · intro h; exact ⟨0, by simp [occT, h]⟩
open Classical in
/-- The fit event always holds, so the fit term of `probe_expect_le` vanishes. -/
theorem notFit_zero (ℓ : LossSeq 2) (ωs : Fin 1 → Bool) (φ : ℕ → ℕ → ℕ → Fin (parT 2).K → Fin 1 → Bool)
    (T : ℕ) (rc0 : RC (parT 2)) :
    (∑ ω : Fin T → RC (parT 2), Pool.P0092.wgt (Pool.P0187.nu (parT 2) (by norm_num) (by norm_num)) ω *
      if Fit (parT 2) ℓ ωs φ T (Pool.P0187.ext (parT 2) rc0 ω) then (0 : ℝ) else 1) = 0 := by
  refine Finset.sum_eq_zero fun ω _ => ?_
  have hf : Fit (parT 2) ℓ ωs φ T (Pool.P0187.ext (parT 2) rc0 ω) := fun t _ => places_occT _
  rw [if_pos hf, mul_zero]
/-- `e^{−40} ≤ 2^{−40}`. -/
lemma exp_neg40_le : Real.exp (-40) ≤ 1 / 2 ^ 40 := by
  have h2 : (2 : ℝ) ^ 40 ≤ Real.exp 40 := by
    rw [show Real.exp 40 = Real.exp 1 ^ 40 by rw [← Real.exp_nat_mul]; norm_num]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 40
  rw [Real.exp_neg, inv_eq_one_div]; exact one_div_le_one_div_of_le (by positivity) h2
open Classical in
/-- **A regime where the bound has content.** At `T = 10000`, `L = 40` (`Wd = 2√1600000 + 240 ≤ 2770`), the
expected probing sum of the one-copy instance is `< S·T = 20000`, the trivial pathwise bound (`probe_sum_le`). -/
theorem probe_expect_parT_nontrivial (ℓ : LossSeq 2) (ωs : Fin 1 → Bool)
    (φ : ℕ → ℕ → ℕ → Fin (parT 2).K → Fin 1 → Bool) (rc0 : RC (parT 2)) :
    Pool.P0129.expect (Pool.P0187.nu (parT 2) (by norm_num) (by norm_num)) 10000 (fun ω =>
        ∑ t ∈ range 10000, ∑ y : Fin (parT 2).S,
          Pool.P0187.probeVal (parT 2) ℓ ωs φ (Pool.P0187.ext (parT 2) rc0 ω) t y)
      < ((parT 2).S : ℝ) * 10000 := by
  have h := probe_expect_le (parT 2) ℓ ωs φ (by norm_num) (by norm_num) rc0 (by norm_num) (by norm_num)
    hlev_parT (by norm_num) (fun _ _ => rfl) hqc_parT 0 le_rfl (fun _ _ => le_rfl) (L := 40) (by norm_num) 10000
  rw [notFit_zero] at h
  have hc : ((univ.filter (fun x : Fin 1 => ωs x = true ∧ (parT 2).E x < 10000)).card : ℝ) ≤ 1 := by
    have := Finset.card_le_univ (univ.filter (fun x : Fin 1 => ωs x = true ∧ (parT 2).E x < 10000))
    rw [Fintype.card_fin] at this; exact_mod_cast this
  set c := ((univ.filter (fun x : Fin 1 => ωs x = true ∧ (parT 2).E x < 10000)).card : ℝ)
  have hW : Wd (parT 2) 40 10000 = 2 * Real.sqrt 1600000 + 240 := by unfold Wd Pool.P0158.widV; norm_num
  have hs : Real.sqrt 1600000 ≤ 1265 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hs0 := Real.sqrt_nonneg (1600000 : ℝ)
  have he := exp_neg40_le
  have h1 : (0 + Wd (parT 2) 40 10000 + ((parT 2).Bmin : ℝ)) * c ≤ 2771 := by
    rw [hW]; norm_num
    calc (2 * Real.sqrt 1600000 + 240 + 1) * c ≤ (2 * Real.sqrt 1600000 + 240 + 1) * 1 :=
          mul_le_mul_of_nonneg_left hc (by positivity)
      _ ≤ 2771 := by linarith
  have h2 : ((parT 2).S : ℝ) * ((10000 : ℕ) : ℝ) * ((Fintype.card (Fin 1) : ℝ) * (((10000 : ℕ) : ℝ) + 1)
      * Real.exp (-40) + 0) ≤ 1 := by
    simp only [Fintype.card_fin]; norm_num
    nlinarith [Real.exp_pos (-40)]
  have : ((parT 2).S : ℝ) = 2 := by norm_num
  push_cast at h h1 h2; rw [this]; linarith
/-- Negative control: an overflowing set (two copies, one slot) is not placed by the capped layout. -/
theorem not_places_overflow : ¬ Places (Pool.P0111.capOcc 1 (Pool.P0095.occSort 1) ({0, 1} : Finset (Fin 3)))
    ({0, 1} : Finset (Fin 3)) := by
  rintro ⟨-, h⟩
  obtain ⟨y, hy⟩ := (h 0).2 (by decide)
  simp [Pool.P0111.capOcc] at hy

end Pool.P0204.Tests
