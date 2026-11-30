import Pool.P0126.FOExp

/-! Tests for P0126. -/

namespace Pool.P0126.Tests

open Pool.P0095 Pool.P0119 Pool.P0111

/-- **Positive control for the good event:** with at least `|ι| + 1` slots and `S ≥ |ι| + 1`, every run is
`GoodA` (so `Pna = 0` is possible). -/
theorem goodA_trivial {ι : Type} [LinearOrder ι] [Fintype ι] (E thr0 : ι → ℕ) (θ : ℝ) (R K D Lv : ℕ)
    (Bt : ℕ → ℕ) (lev : ℕ → ℕ → ℕ) (s : ℕ) (L : ℕ → ι → ℝ) (T S : ℕ) (ωs : ι → Bool)
    (φ : ℕ → ℕ → ℕ → Fin K → ι → Bool) (y : ℕ → Fin s) (hs : Fintype.card ι + 1 ≤ s)
    (hS : Fintype.card ι + 1 ≤ S) :
    GoodA E thr0 θ R K D Lv Bt lev s L T S ωs φ y :=
  ⟨fun _ _ => (Nat.add_le_add_right (Finset.card_le_univ _) 1).trans hs,
   fun _ _ _ _ => (Nat.add_le_add_right (Finset.card_le_univ _) 1).trans hS⟩

/-- **Negative control:** with no slot at all (`s = 0`) no run is `GoodA` before a positive horizon. -/
theorem not_goodA_zero {ι : Type} [LinearOrder ι] [Fintype ι] (E thr0 : ι → ℕ) (θ : ℝ) (R K D Lv : ℕ)
    (Bt : ℕ → ℕ) (lev : ℕ → ℕ → ℕ) (L : ℕ → ι → ℝ) (T S : ℕ) (hT : 0 < T) (ωs : ι → Bool)
    (φ : ℕ → ℕ → ℕ → Fin K → ι → Bool) (y : ℕ → Fin 0) :
    ¬ GoodA E thr0 θ R K D Lv Bt lev 0 L T S ωs φ y := fun h => by
  have := h.1 0 hT; omega

/-- The epoch-ratio hypothesis `hρ` holds with `ρ = 2` for halving epochs `Bt j = 2^(D-1-j)`. -/
example (D : ℕ) : ∀ j, j + 1 < D → ((2 ^ (D - 1 - j) : ℕ) : ℝ) ≤ 2 * ((2 ^ (D - 1 - (j + 1)) : ℕ) : ℝ) := by
  intro j hj
  have : D - 1 - j = (D - 1 - (j + 1)) + 1 := by omega
  rw [this, pow_succ]; push_cast; linarith

end Pool.P0126.Tests
