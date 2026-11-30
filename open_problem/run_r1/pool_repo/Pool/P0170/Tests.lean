import Pool.P0170.ZGood
import Pool.P0126.Tests
import Pool.P0164.Tests

/-! Tests for P0170. -/

namespace Pool.P0170.Tests

open Pool.P0095 Pool.P0082 Pool.P0048 Pool.P0164

attribute [local instance] coinFintype

/-- **Positive control (joint satisfiability of `count_bad_Z_closed`, trivial regime: here the bound exceeds the trivial
count `D·NE = 2`)**: on P0126's test instance (`ι = Fin 2`, `NE = 2`,
`D = 1`, `Lv = 2`, `Ld = Lt = 0`, `K = 20`, `s = 53`, `θ = 106`, `R = 1`, `s0 = 2`, `S' = 16`, `M0 = 16`, `kk = 0`,
`ps = 1`, `q = 0`, `δs = 0`, zero losses), for every retirement rule `rh`, every hypothesis is discharged. -/
example (rh : ℕ → Fin 2 → (ℕ → ℝ) → Bool) :=
  count_bad_Z_closed (ι := Fin 2) (fun c => c.val) (fun _ => 0) 106 1 20 1 2 (fun _ => 1) 53 (fun _ _ => 0) rh
    (NE := 2) (Lt := 0) (Ld := 0)
    ⟨by norm_num, fun _ => by norm_num, fun r hr => by omega, rfl⟩ (by norm_num) le_rfl
    (fun _ a => ⟨a % 2, Nat.mod_lt _ (by norm_num)⟩)
    (fun _ a _ _ ha => by show a % 2 = a; exact Nat.mod_eq_of_lt ha)
    (fun _ a hj _ _ => by show 0 = _; omega)
    (by norm_num) le_rfl le_rfl (by norm_num) (fun a b h => by simpa using h) (by norm_num)
    (fun _ _ => le_rfl) (fun _ _ => by norm_num) le_rfl (by norm_num) 16 0 (by norm_num) (by norm_num)
    (by norm_num) 2 0
    (fun a r _ _ => by
      refine le_of_eq (Finset.sum_eq_zero fun F _ => ?_)
      have hF : F.card ≤ 2 := by
        have := Finset.card_le_univ F; simpa using this
      rw [ite_eq_right_iff.2 (fun h => absurd h (by omega)), mul_zero])
    16 (by norm_num) (by norm_num) (by norm_num)

/-- Negative control: with no slot (`s = 0`), no run is `GoodAZ` before a positive horizon. -/
example {ι : Type} [LinearOrder ι] [Fintype ι] (E thr0 : ι → ℕ) (θ : ℝ) (R K D Lv : ℕ) (Bt : ℕ → ℕ)
    (lev : ℕ → ℕ → ℕ) (L : ℕ → ι → ℝ) (rh : ℕ → ι → (ℕ → ℝ) → Bool) (T S : ℕ) (hT : 0 < T) (ωs : ι → Bool)
    (φ : ℕ → ℕ → ℕ → Fin K → ι → Bool) (y : ℕ → Fin 0) :
    ¬ GoodAZ E thr0 θ R K D Lv Bt lev 0 L rh T S ωs φ y := fun h => by
  have := h.1 0 hT; omega

end Pool.P0170.Tests
