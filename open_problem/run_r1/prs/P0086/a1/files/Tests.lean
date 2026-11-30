import Pool.P0086.Asm
import Pool.P0065.Tests

/-!
# Tests for the threaded walk assembly

* `hyp_evW_instance` (positive control): on P0065's concrete finite instance (copy type `Fin 4`, two
  threads), the walk data `evW` satisfies P0057's `Hyp`, so `run_bound_closed` applies to a concrete
  process (its hypotheses on `cstar` are satisfiable).
* `card_walk_instance`: `card_walk_le` on that instance.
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

end Pool.P0086.Tests
