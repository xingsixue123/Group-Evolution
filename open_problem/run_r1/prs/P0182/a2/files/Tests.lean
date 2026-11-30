import Pool.P0182.ZWalk
import Pool.P0065.Tests

/-!
# Tests for `Pool.P0182.ZWalk`

* `hypB_zW` instantiated on P0065's two-thread example (`Bx`, four copies `cst`, horizon 2): the hypotheses are
  satisfiable for every retirement rule `rh` and every slot sequence.
* `next_grid` on that example: the walk stays on the grid.
* Negative control for the (b″) branch: without retirement no walk point is a (b″)-end.
* Off-grid opportunities are `bad`.
* Positive controls for the classification on a concrete run (one copy, one thread `D = 1`, `Bt = 1`, `K = 0`
  merge rounds, so merges only move copies up a level and never remove them):
  - the copy sampled and retiring at boundary `1`: the outcome is `bev 1 (curT …)`;
  - the copy NOT sampled (degenerate: it never enters, so it is absent at boundary `1`): the outcome is `cov 1`.
  A cover outcome with an actual removal by a filter chain is not exhibited (it needs `K ≥ 1` and a computed cover).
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

/-! ### Positive controls on a concrete run -/

def E1 : Fin 1 → ℕ := fun _ => 0
def T1 : Fin 1 → ℕ := fun _ => 0

/-- With `K = 0` merge rounds the sampled copy is in a pool at boundary `1`. -/
lemma alive_one (ωs : Fin 1 → Bool) (h : ωs 0 = true) (θ : ℝ) (C : Fin 1 → ℕ → ℝ)
    (φ : ℕ → ℕ → ℕ → Fin 0 → Fin 1 → Bool) :
    Alive E1 T1 C θ 0 0 1 2 (fun _ => 1) (fun _ _ => 0) ωs φ 1 0 := by
  refine ⟨0, 1, ?_⟩
  simp [tpools, Pool.P0052.mergeUpTo, Pool.P0052.mergeOne, startPools, sample, inherit, newAtT, canonT,
    Pool.P0042.iter, E1, T1, h]

/-- An unsampled copy is in no pool. -/
lemma not_alive_one (ωs : Fin 1 → Bool) (h : ωs 0 = false) (θ : ℝ) (C : Fin 1 → ℕ → ℝ)
    (φ : ℕ → ℕ → ℕ → Fin 0 → Fin 1 → Bool) :
    ¬ Alive E1 T1 C θ 0 0 1 2 (fun _ => 1) (fun _ _ => 0) ωs φ 1 0 := by
  rintro ⟨r, ℓ, hc⟩
  have he := tpools_erase (E := E1) (thr0 := T1) (C := C) (θ := θ) (R := 0) (D := 1) (Lv := 2)
    (Bt := fun _ => 1) (lev := fun _ _ => 0) (0 : Fin 1) ωs ωs (fun _ _ => rfl) h φ φ
    (fun _ _ _ k => k.elim0) (fun _ _ _ _ _ _ => rfl) 1 r ℓ
  rw [← he] at hc
  simp at hc

/-- **Positive control, (b″) branch**: sampled, retiring at boundary `1`, present there ⇒ `bev 1 _`. -/
example (θ : ℝ) (C : ℕ → ℕ → Fin 1 → ℕ → ℝ) (φ : ℕ → ℕ → ℕ → ℕ → ℕ → Fin 0 → Fin 1 → Bool) :
    zOut E1 T1 θ 0 0 1 2 (fun _ => 1) (fun _ _ => 0) 1 (fun _ _ => 0) C (fun _ _ _ => true) φ
      (fun _ _ y _ => y = 1) 0 0 = .bev 1 (curT E1 T1 1 (fun _ => 1) 0 1) :=
  zOut_eq_bev_of (by norm_num) (by norm_num) le_rfl rfl (fun y h1 h2 => by omega)
    (fun y h1 h2 => by
      obtain rfl : y = 1 := by omega
      exact alive_one _ rfl θ (C 0 0) (φ 0 0))

/-- **Positive control, cover branch** (degenerate: the copy is unsampled, so absent at boundary `1`) ⇒ `cov 1`. -/
example (θ : ℝ) (C : ℕ → ℕ → Fin 1 → ℕ → ℝ) (φ : ℕ → ℕ → ℕ → ℕ → ℕ → Fin 0 → Fin 1 → Bool) :
    zOut E1 T1 θ 0 0 1 2 (fun _ => 1) (fun _ _ => 0) 1 (fun _ _ => 0) C (fun _ _ _ => false) φ
      (fun _ _ _ _ => False) 0 0 = .cov 1 :=
  zOut_eq_cov_of (by norm_num) (by norm_num) le_rfl (not_alive_one _ rfl θ (C 0 0) (φ 0 0))
    (fun y h1 h2 => by omega) (fun y h1 h2 => by omega)

end Pool.P0182
