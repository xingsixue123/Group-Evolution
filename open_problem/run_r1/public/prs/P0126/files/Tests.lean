import Pool.P0126.FOExp

/-! Tests for P0126. -/

namespace Pool.P0126.Tests

open Pool.P0095 Pool.P0119 Pool.P0111 Pool.P0082 Pool.P0048

attribute [local instance] coinFintype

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


/-- With zero losses the realized estimate history of every copy is constant in time. -/
theorem Chat_const_of_L_zero {ι : Type} [LinearOrder ι] [Fintype ι] (E thr0 : ι → ℕ) (θ : ℝ) (R K D Lv : ℕ)
    (Bt : ℕ → ℕ) (lev : ℕ → ℕ → ℕ) (s : ℕ) (occ : Finset ι → Fin s → Option ι) (ωs : ι → Bool)
    (φ : ℕ → ℕ → ℕ → Fin K → ι → Bool) (y : ℕ → Fin s) (x : ι) :
    ∀ t, Chat E thr0 θ R K D Lv Bt lev s (fun _ _ => (0 : ℝ)) occ ωs φ y x t =
      Chat E thr0 θ R K D Lv Bt lev s (fun _ _ => (0 : ℝ)) occ ωs φ y x 0
  | 0 => rfl
  | t + 1 => by
      rw [Chat_succ, Chat_const_of_L_zero E thr0 θ R K D Lv Bt lev s occ ωs φ y x t]
      simp

/-- The uniform law on `Fin 53`. -/
noncomputable def unif53 : PMF (Fin 53) :=
  PMF.ofFintype (fun _ => (53 : ENNReal)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num))

lemma unif53_toReal (z : Fin 53) : (unif53 z).toReal = 1 / ((53 : ℕ) : ℝ) := by
  simp [unif53]

/-- **Positive control for the main theorem (non-vacuity of `expected_regret_FO`)**: on a concrete instance
(`ι = Fin 2`, `NE = 2`, `D = 1`, `Lv = 2`, `Ld = Lt = 0`, `K = 20`, `s = 53`, `θ = 106`, `R = 1`, `s0 = 2`,
`S' = 16`, `M0 = 16`, `kk = 0`, `ps = 1`, `q = 0`, `δs = 0`, `x = 1`, zero losses, comparator `g = 0`, learner
`A = 0`, `α = β = Bep = ρ = 0`, uniform slots) every hypothesis of `expected_regret_FO` is discharged, so the theorem
yields a finite bound. -/
theorem expected_regret_FO_instance :
    ∃ b : ℝ, ∑ ω, wtv (Pool.P0091.pC 1 0) ω * ∑ yy : Fin 2 → Fin 53,
      Pool.P0070.wR (fun _ => 1 / ((53 : ℕ) : ℝ)) yy * ∑ u ∈ Finset.range 2,
        ((fun (_ : SlotC 2 1 0 20 × Fin 2 → Bool) (_ : Fin 2 → Fin 53) (_ : ℕ) => (0 : ℝ)) ω yy u -
          (fun _ : ℕ => (0 : ℝ)) u) ≤ b :=
  ⟨_, expected_regret_FO (ι := Fin 2) (E := fun c => c.val) (thr0 := fun _ => 0) (θ := 106) (R := 1) (K := 20)
    (D := 1) (Lv := 2) (Bt := fun _ => 1) (NE := 2) (Lt := 0) (s := 53) (L := fun _ _ => 0) (Ld := 0)
    ⟨by norm_num, fun _ => by norm_num, fun r hr => by omega, rfl⟩ (by norm_num) le_rfl (by norm_num)
    (fun _ a => ⟨a % 2, Nat.mod_lt _ (by norm_num)⟩)
    (fun _ a _ _ ha => by show a % 2 = a; exact Nat.mod_eq_of_lt ha)
    (fun _ a hj _ _ => by show 0 = _; omega)
    (fun _ _ => le_rfl) (fun _ _ => by norm_num)
    (fun _ => 0) (fun _ _ _ _ _ _ => rfl)
    (fun _ _ _ => 0) 0 0 0 le_rfl le_rfl (by norm_num) le_rfl le_rfl
    (fun ω yy f a b _ _ => by
      rw [Chat_const_of_L_zero _ _ _ _ _ _ _ _ _ _ _ _ _ _ f b,
        Chat_const_of_L_zero _ _ _ _ _ _ _ _ _ _ _ _ _ _ f a]
      simp)
    (fun _ _ _ => by norm_num) 0 le_rfl (fun j hj => by omega)
    (by norm_num) le_rfl le_rfl (by norm_num) (fun a b _ => by simpa using ‹a ≤ b›)
    (by norm_num) 16 0 (by norm_num) (by norm_num) (by norm_num) 2 0
    (fun a r _ _ => by
      refine le_of_eq (Finset.sum_eq_zero fun F _ => ?_)
      have hF : F.card ≤ 2 := by
        have := Finset.card_le_univ F; simpa using this
      rw [ite_eq_right_iff.2 (fun h => absurd h (by omega)), mul_zero])
    16 (by norm_num) (by norm_num) (by norm_num) unif53 unif53_toReal one_pos⟩

end Pool.P0126.Tests
