import Pool.P0086.Asm
import Pool.P0065.Tests

/-!
# Tests for the threaded walk assembly

* `hyp_evW_instance` (positive control): on P0065's concrete finite instance (copy type `Fin 4`, two
  threads), the walk data `evW` satisfies P0057's `Hyp`, so `run_bound_closed` applies to a concrete
  process (its hypotheses on `cstar` are satisfiable).
* `card_walk_instance`: `card_walk_le` on that instance.
* `run_bound_closed_instance` (positive control): `run_bound_closed` applies on that instance with the
  learner, the copies' losses and the comparator all identically `0` (`α = β = Bep = θ = 0`, `R = 1`);
  its hypotheses `hA`, `hBep`, `hg` are satisfiable.
* `not_hyp_self` (negative control): walk data that removes a copy at its own entry time
  (`t τ r = some τ`) violates P0057's `Hyp` (field `lb`), so `Hyp` is not vacuous; `evW` satisfies it
  only because removal times come from P0065's process.
-/

namespace Pool.P0086.Tests

open Pool.P0065 Pool.P0065.Tests Pool.P0086

lemma hyp_evW_instance (ωs : Fin 4 → Bool) (φ : ℕ → ℕ → ℕ → Fin 1 → Fin 4 → Bool) :
    Pool.P0057.Hyp 2 2 Bx (evW Ec Thc (fun _ _ => (0 : ℝ)) 0 1 1 2 2 Bx (fun _ _ => 0) 2 cst ωs φ) :=
  hyp_evW (E := Ec) (thr0 := Thc) (C := fun _ _ => (0 : ℝ)) (θ := 0) (R := 1) (K := 1) (D := 2)
    (Lv := 2) (Bt := Bx) (lev := fun _ _ => 0) btHyp_example (by norm_num) (fun _ _ => by norm_num)
    (T := 2) (by decide) cst cst_E cst_thr ωs φ

lemma card_walk_instance (ωs : Fin 4 → Bool) (φ : ℕ → ℕ → ℕ → Fin 1 → Fin 4 → Bool) :
    ((Pool.P0057.theWalk 2 2 Bx (evW Ec Thc (fun _ _ => (0 : ℝ)) 0 1 1 2 2 Bx (fun _ _ => 0) 2 cst ωs φ)).length
      : ℝ) ≤ 2 / Bx 0 + ∑ j ∈ Finset.range (2 - 1), (Bx j : ℝ) *
        Pool.P0057.nBad 2 Bx (evW Ec Thc (fun _ _ => (0 : ℝ)) 0 1 1 2 2 Bx (fun _ _ => 0) 2 cst ωs φ) j /
          Bx (j + 1) :=
  card_walk_le (hyp_evW_instance ωs φ)

lemma run_bound_closed_instance (ωs : Fin 4 → Bool) (φ : ℕ → ℕ → ℕ → Fin 1 → Fin 4 → Bool) :
    ∑ u ∈ Finset.range 2, ((fun _ => (0 : ℝ)) u - (fun _ => (0 : ℝ)) u) ≤
      ((0 : ℝ) + (1 : ℕ) * 0) * (2 / Bx 0 + ∑ j ∈ Finset.range (2 - 1), (Bx j : ℝ) *
        Pool.P0057.nBad 2 Bx (evW Ec Thc (Pool.P0061.cumL (fun _ _ => (0 : ℝ))) 0 1 1 2 2 Bx
          (fun _ _ => 0) 2 cst ωs φ) j / Bx (j + 1)) +
        0 * (2 : ℕ) + 0 * (Bx (2 - 1) * Pool.P0057.nBad 2 Bx (evW Ec Thc
          (Pool.P0061.cumL (fun _ _ => (0 : ℝ))) 0 1 1 2 2 Bx (fun _ _ => 0) 2 cst ωs φ) (2 - 1) : ℕ) :=
  run_bound_closed (E := Ec) (thr0 := Thc) (θ := 0) (R := 1) (K := 1) (D := 2) (Lv := 2) (Bt := Bx)
    (lev := fun _ _ => 0) btHyp_example (by norm_num) (fun _ _ => by norm_num) (T := 2) (by decide)
    (fun _ _ => 0) cst cst_E cst_thr (fun _ => 0) (fun _ _ _ _ _ _ => rfl) ωs φ (fun _ => 0) 0 0 0
    le_rfl le_rfl le_rfl le_rfl le_rfl (fun _ _ _ _ _ => by simp) (fun _ => by simp)

/-- Negative control: removing a copy at its own entry time violates `Hyp.lb`. -/
lemma not_hyp_self : ¬ Pool.P0057.Hyp 2 2 Bx (fun τ _ => some τ) := by
  intro h
  have := h.lb 0 0 0 (dvd_zero _) (by norm_num) (by norm_num) rfl
  simp [Bx] at this

end Pool.P0086.Tests
