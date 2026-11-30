import Pool.P0182.ZWalk
import Pool.P0065.Tests

/-!
# Tests for `Pool.P0182.ZWalk`

* `hypB_zW` instantiated on P0065's two-thread example (`Bx`, four copies `cst`, horizon 2): the hypotheses are
  satisfiable for every retirement rule `rh` and every slot sequence.
* `next_grid` on that example: the walk stays on the grid.
* Negative control for the (b″) branch: without retirement no walk point is a (b″)-end.
* Off-grid opportunities are `bad`.
-/

namespace Pool.P0182

open Pool.P0065 Pool.P0065.Tests Pool.P0135

example (θ : ℝ) (L : ℕ → Fin 4 → ℝ) (sl : ℕ → Fin 1) (rh : ℕ → Fin 4 → (ℕ → ℝ) → Bool)
    (ωs : Fin 4 → Bool) (φ : ℕ → ℕ → ℕ → Fin 1 → Fin 4 → Bool) :
    HypB 2 2 Bx (zW Ec Thc θ 1 1 2 2 Bx (fun _ _ => 0) 1 L sl rh 2 cst ωs φ) (fun _ => .bad) :=
  hypB_zW (Lv := 2) btHyp_example (by norm_num) (fun _ _ => by norm_num) (by decide) cst cst_E cst_thr ωs φ

example (e : ℕ) : Pool.P0135.next 2 Bx e = .grid e (Pool.P0057.canon 2 Bx e) := next_grid btHyp_example e

/-- Negative control: with the never-retiring rule there is no (b″) walk point. -/
example (θ : ℝ) (C : ℕ → ℕ → Fin 4 → ℕ → ℝ) (ωs : ℕ → ℕ → Fin 4 → Bool)
    (φ : ℕ → ℕ → ℕ → ℕ → ℕ → Fin 1 → Fin 4 → Bool) (τ r e j : ℕ) :
    zOut Ec Thc θ 1 1 2 2 Bx (fun _ _ => 0) 2 cst C ωs φ (fun _ _ _ _ => False) τ r ≠ .bev e j :=
  zOut_ne_bev_of_noRet (fun _ h => h)

/-- Off the grid (here: beyond the horizon) the outcome is `bad`. -/
example (θ : ℝ) (C : ℕ → ℕ → Fin 4 → ℕ → ℝ) (ωs : ℕ → ℕ → Fin 4 → Bool)
    (φ : ℕ → ℕ → ℕ → ℕ → ℕ → Fin 1 → Fin 4 → Bool) (ret : ℕ → ℕ → ℕ → Fin 4 → Prop) :
    zOut Ec Thc θ 1 1 2 2 Bx (fun _ _ => 0) 2 cst C ωs φ ret 5 0 = .bad :=
  zOut_offgrid (by omega)

end Pool.P0182
