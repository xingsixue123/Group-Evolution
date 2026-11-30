import Pool.P0073.Prob

/-!
# Tests for the threaded pool sizes

* `goodRunT_trivial` (positive control): `GoodRunT` holds whenever `s0` and `M0` are at least the number
  of copies (so the good-run hypothesis is satisfiable for every coin pattern).
* `card_bound_instance`: the deterministic bound `tpools_card_le` applies with these parameters
  (`S = M0 = |ι|`, `ρ = 0`).
-/

namespace Pool.P0073.Tests

open Pool.P0065 Pool.P0073 Pool.P0052 Pool.P0042

variable {ι : Type*} [LinearOrder ι] [Fintype ι] (E thr0 : ι → ℕ) (C : ι → ℕ → ℝ) (θ : ℝ)
  (R K D Lv : ℕ) (Bt : ℕ → ℕ) (lev : ℕ → ℕ → ℕ)

lemma goodRunT_trivial (ωs : ι → Bool) (φ : ℕ → ℕ → ℕ → Fin K → ι → Bool) (NE : ℕ) (ρ : ℝ) :
    GoodRunT E thr0 C θ R K D Lv Bt lev ωs φ NE (Fintype.card ι) (Fintype.card ι) ρ := by
  refine ⟨fun a _ r _ _ => Finset.card_le_univ _, fun a _ r _ _ ℓ _ => ?_⟩
  exact le_trans (by exact_mod_cast Finset.card_le_univ _) (le_max_left _ _)

lemma card_bound_instance (hB : BtHyp D Bt) (hLv : 0 < Lv) (hlev : ∀ r a, lev r a + 1 < Lv)
    (ωs : ι → Bool) (φ : ℕ → ℕ → ℕ → Fin K → ι → Bool) (NE : ℕ) :
    ∀ a ≤ NE, ∀ r ℓ, ℓ ≠ 0 →
      ((tpools E thr0 C θ R K D Lv Bt lev ωs φ a r ℓ).card : ℝ) ≤ Fintype.card ι :=
  fun a ha r ℓ hℓ => (tpools_card_le hB hLv hlev ωs φ NE (Fintype.card ι) (Fintype.card ι) 0
    (Fintype.card ι) le_rfl (goodRunT_trivial E thr0 C θ R K D Lv Bt lev ωs φ NE 0) le_rfl
    (Nat.cast_nonneg _) (by simp) a ha).1 r ℓ hℓ

/-- Non-trivial arithmetic control: the contraction hypothesis `hρS` of `tpools_card_le` and
`prob_tpools_large_le`, with `ρ = (1 - 1/(4R))^K`, holds with `R = 1`, `K = 10`, `D = 1`, `Lv = 2`,
`s0 = 1` and `S = M0 = 16` (so `16 * R ≤ M0 ≤ S`); `S = 16` is below `|ι|` whenever `ι` has more than
16 elements. It does not exhibit a coin pattern on which `GoodRunT` holds non-trivially. -/
example : (1 - 1 / (4 * ((1 : ℕ) : ℝ))) ^ (10 : ℕ) *
    ((16 : ℝ) + (((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) * ((2 : ℕ) : ℝ) * 16)) ≤ 16 := by
  norm_num

end Pool.P0073.Tests
