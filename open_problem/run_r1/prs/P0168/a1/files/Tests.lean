import Pool.P0168.HypZ

/-!
# Tests for P0168

* `hyp_grid_inst`: the hypotheses of `hypB_outZ_grid` are jointly satisfiable with three copies (one thread, unit epochs,
  `E = id`), for any update rule, any filter bits and any sampling bits; so the theorem is not vacuous.
* `hyp_pen_inst`: the same for `hypB_outZ` with two threads (epochs `2, 1`), a holding thread drawing no filters.
* `outZ_bad_T0` (control): with horizon `T = 0` nothing can end, the outcome is `bad`.
* `not_cov_of_bev` (negative control on the unpacking): an outcome cannot be both `cov e` and `bev e' j`.
-/

namespace Pool.P0168.Tests

open Pool.P0065 Pool.P0156

/-- Three copies, entry times `0, 1, 2`, all in thread `0`. -/
def E3 : Fin 3 → ℕ := fun i => i
def thr3 : Fin 3 → ℕ := fun _ => 0
def cstar3 : ℕ → ℕ → Fin 3 := fun _ a => ⟨a % 3, Nat.mod_lt _ (by norm_num)⟩

theorem hyp_grid_inst (θ : ℝ) (R K : ℕ)
    (upd : ℕ → (ℕ → ℕ → Finset (Fin 3)) → (Fin 3 → ℕ → ℝ) → Finset (Fin 3) → (Fin 3 → ℝ) × Finset (Fin 3))
    (ωs : Fin 3 → Bool) (φ : ℕ → ℕ → ℕ → Fin K → Fin 3 → Bool) :
    Pool.P0135.HypB 1 3 (fun _ => 1)
      (fun τ r => outZ E3 thr3 θ R K 1 2 (fun _ => 1) (fun _ _ => 0) upd ∅ (1 - 1) 3 ωs φ (cstar3 r τ))
      (fun _ => .bad) := by
  refine hypB_outZ_grid ⟨by norm_num, fun _ => by norm_num, fun r hr => by omega, rfl⟩ (by norm_num)
    (fun _ _ => by norm_num) (one_dvd 3) cstar3 ?_ ?_
  · intro j a _ _ ha
    simp [E3, cstar3, Nat.mod_eq_of_lt ha]
  · intro j a hj _ _
    simp [thr3]; omega

/-- Two threads with epochs `2, 1`; thread `1` is the holding thread (no filters). Copy `2a + j` enters thread `j` at
unit `a`. -/
def Bt2 : ℕ → ℕ := fun r => if r = 0 then 2 else 1
def thr2 : Fin 4 → ℕ := fun i => (i : ℕ) % 2
def E4 : Fin 4 → ℕ := fun i => (i : ℕ) / 2
def cstar4 : ℕ → ℕ → Fin 4 := fun j a => ⟨2 * (a % 2) + j % 2, by omega⟩

theorem hyp_pen_inst (θ : ℝ) (R K : ℕ)
    (upd : ℕ → (ℕ → ℕ → Finset (Fin 4)) → (Fin 4 → ℕ → ℝ) → Finset (Fin 4) → (Fin 4 → ℝ) × Finset (Fin 4))
    (ωs : Fin 4 → Bool) (φ : ℕ → ℕ → ℕ → Fin K → Fin 4 → Bool) (hpen : ∀ a ℓ k x, φ 1 a ℓ k x = false) :
    Pool.P0135.HypB 1 2 Bt2
      (fun τ r => outZ E4 thr2 θ R K 2 2 Bt2 (fun _ _ => 0) upd ∅ (2 - 2) 2 ωs φ (cstar4 r τ))
      (fun u => outZ E4 thr2 θ R K 2 2 Bt2 (fun _ _ => 0) upd ∅ (2 - 2) 2 ωs φ (cstar4 (2 - 1) u)) := by
  refine hypB_outZ ⟨by norm_num, fun r => by unfold Bt2; split_ifs <;> norm_num,
    fun r hr => by have : r = 0 := by omega
                   subst this; simp [Bt2], by simp [Bt2]⟩ le_rfl (by norm_num)
    (fun _ _ => by norm_num) (by simp [Bt2]) cstar4 ?_ ?_ hpen
  · intro j a hj _ ha
    simp only [E4, cstar4]
    omega
  · intro j a hj _ _
    simp only [thr2, cstar4]
    omega

theorem outZ_bad_T0 {ι : Type*} [LinearOrder ι] [Fintype ι] (E thr0 : ι → ℕ) (θ : ℝ) (R K D Lv : ℕ)
    (Bt : ℕ → ℕ) (lev : ℕ → ℕ → ℕ)
    (upd : ℕ → (ℕ → ℕ → Finset ι) → (ι → ℕ → ℝ) → Finset ι → (ι → ℝ) × Finset ι) (aux0 : Finset ι)
    (jmax : ℕ) (ωs : ι → Bool) (φ : ℕ → ℕ → ℕ → Fin K → ι → Bool) (c : ι) :
    outZ E thr0 θ R K D Lv Bt lev upd aux0 jmax 0 ωs φ c = .bad := by
  classical
  have h1 : retT E thr0 θ R K D Lv Bt lev upd aux0 0 ωs φ c = none := by
    unfold retT; rw [dif_neg]; rintro ⟨y, h1, h2, -⟩; omega
  have h2 : remT E thr0 θ R K D Lv Bt lev upd aux0 0 ωs φ c = none := by
    unfold remT; rw [dif_neg]; rintro ⟨y, h1, h2, -⟩; omega
  unfold outZ; rw [h1, h2]

theorem not_cov_of_bev {ι : Type*} [LinearOrder ι] [Fintype ι] (E thr0 : ι → ℕ) (θ : ℝ) (R K D Lv : ℕ)
    (Bt : ℕ → ℕ) (lev : ℕ → ℕ → ℕ)
    (upd : ℕ → (ℕ → ℕ → Finset ι) → (ι → ℕ → ℝ) → Finset ι → (ι → ℝ) × Finset ι) (aux0 : Finset ι)
    (jmax T : ℕ) (ωs : ι → Bool) (φ : ℕ → ℕ → ℕ → Fin K → ι → Bool) (c : ι) {e e' j : ℕ}
    (h : outZ E thr0 θ R K D Lv Bt lev upd aux0 jmax T ωs φ c = .bev e' j) :
    outZ E thr0 θ R K D Lv Bt lev upd aux0 jmax T ωs φ c ≠ .cov e := by
  rw [h]; exact fun h' => by cases h'

end Pool.P0168.Tests
