import Pool.P0207.Assemble
import Pool.P0194.Tests

/-!
# Tests for P0207, on P0194's test instance `Pool.P0194.Tests.par` (one copy, one thread with one slot of weight 1/2,
`wB = wE = 1/4`, `cB = 4`, constant BASE pulling arm 1, margin −1).
-/

namespace Pool.P0207.Tests

open Pool.P0001 Pool.P0050 Pool.P0194 Pool.P0194.Tests Pool.P0200 Pool.P0207

variable (ℓ : LossSeq 2) (ω : ℕ → RC par)

/-- Positive control: B̂ recomputed from the external history after one BASE round with loss 1 on BASE's arm is
`cB = 4`, as P0194's `Bh`. -/
theorem bhE_base (h : (ω 0).1 = none) (hl : ℓ 0 1 = true) :
    BhE par ℓ (fun v => extR par (ω v)) 1 = 4 ∧ Bh par ℓ ω 1 = 4 := by
  have hb : isB par (ω 0).1 = true := by simp [isB, h]
  refine ⟨?_, ?_⟩
  · simp [BhE, extR, hb, hl, cst]
  · rw [Bh_eq]; simp [BhE, extR, hb, hl, cst]

/-- Negative control: an exploitation round does not move B̂. -/
theorem bhE_exploit (h : (ω 0).1 = some none) : BhE par ℓ (fun v => extR par (ω v)) 1 = 0 := by
  have hb : isB par (ω 0).1 = false := by simp [isB, h]
  simp [BhE, extR, hb]

/-- Negative control: the rule never fires before the copy's entry. -/
theorem rule_before_entry (Λ : Fin 1 → ℕ → ℝ) (Bh : ℕ → ℝ) (u : ℕ) (h : ℕ → ℝ) :
    rhOf (fun _ : Fin 1 => u + 1) 1 Λ Bh u 0 h = false := by
  simp [rhOf]

/-- Positive control: the rule fires at a check when the margin is met. -/
theorem rule_fires (h : ℕ → ℝ) (hh : h 1 - h 0 ≥ 0) :
    rhOf (fun _ : Fin 1 => 0) 1 (fun _ _ => -1) (fun _ => 0) 0 0 h = true := by
  simp only [rhOf, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨le_rfl, one_dvd _⟩, ?_⟩
  linarith

/-- The test instance's round weights form a law, so `count_bad_round` and `exp_walkRHS_round` apply to it. -/
theorem par_isLaw : par.IsLaw := by
  refine ⟨by norm_num, by norm_num, fun _ => by norm_num, ?_⟩
  simp
  norm_num

/-- The slot permutation action preserves P0194's weights on the test instance. -/
theorem perm_weight (τ : (j : Fin par.D) → Equiv.Perm (Fin (par.sl j))) (rc : RC par) :
    wR par ((permActR par).act τ rc) = wR par rc := (permActR par).μ_act τ rc

end Pool.P0207.Tests

/-! ### Joint satisfiability of the main theorems

A second instance `parBig` (two copies with entry units `0, 1`, one thread of `53` slots of rate `1/106`, entry-order
layout, schedule `levTh 0`, `wB = wE = 1/4`), on which every side condition of `count_bad_round` (P0185's closed-form
conditions with `NE = 2`, `ps = 1`, `q = 0`) holds; its layout and schedule are those of the counted runs, so
`pool_eq_sort` applies. These are instantiation checks only (with `ps = 1` every copy is sampled and the counted set
is empty). -/

namespace Pool.P0207.Tests2

open Pool.P0001 Pool.P0050 Pool.P0194 Pool.P0194.Tests Pool.P0200 Pool.P0207 Pool.P0176

theorem occSort_mem' {s : ℕ} {V : Finset (Fin 2)} {y : Fin s} {x : Fin 2}
    (h : Pool.P0095.occSort s V y = some x) : x ∈ V := by
  unfold Pool.P0095.occSort at h
  split_ifs at h with hy
  cases h
  exact (Finset.mem_sort _).1 (List.getElem_mem _)

noncomputable abbrev parBig : ParD 2 (Fin 2) where
  E c := c.val
  thr0 _ := 0
  θ := 212
  R := 1
  K := 20
  D := 1
  Lv := 2
  Bt _ := 1
  lev := Pool.P0085.levTh 0 (fun _ => 1)
  sl _ := 53
  xr _ := 1 / 106
  lay := sortLay (fun _ => 53)
  arm _ := 0
  wB := 1 / 4
  wE := 1 / 4
  cB := 4
  Bmin := 1
  Λ _ _ := -1
  AB := cst
  N := 1
  σA := Unit
  sA0 := ()
  draw _ _ _ := none
  updA _ _ _ _ _ := ()
  lay_mem _ _ _ _ h := occSort_mem' h
  draw_mem _ _ _ _ h := by simp at h

theorem parBig_isLaw : parBig.IsLaw := by
  refine ⟨by norm_num, by norm_num, fun _ => by norm_num, ?_⟩
  simp
  norm_num

theorem parBig_bt : Pool.P0065.BtHyp parBig.D parBig.Bt :=
  ⟨by norm_num, fun _ => by norm_num, fun r hr => by simp at hr, rfl⟩

/-- `pool_eq_sort` applies: the instance's layout and schedule are those of the counted runs. -/
example (ℓ : LossSeq 2) (rc0 : RC parBig) (yy : Fin 2 → RC parBig) (ωs : Fin 2 → Bool)
    (φ : ℕ → ℕ → ℕ → Fin parBig.K → Fin 2 → Bool) (u : ℕ) (hu : u ≤ 2) :=
  pool_eq_sort parBig ℓ ωs φ (Ld := 0) rfl rfl rc0 yy u hu

/-- **`count_bad_round` instantiated** on `parBig`: every hypothesis is discharged. -/
example (ℓ : LossSeq 2) :=
  count_bad_round parBig ℓ parBig_isLaw (by norm_num) parBig_bt (Ld := 0) (NE := 2) (Lt := 0) (by norm_num) le_rfl
    (fun _ a => ⟨a % 2, Nat.mod_lt _ (by norm_num)⟩)
    (fun _ a _ _ ha => by show a % 2 = a; exact Nat.mod_eq_of_lt ha)
    (fun _ a hj _ _ => by show 0 = _; simp at hj; omega)
    (ps := 1) (q := 0) (by norm_num) le_rfl le_rfl (by norm_num) (fun a b h => by simpa using h)
    (xmin := 1 / 106) (by norm_num) (fun _ => le_rfl) (by norm_num) le_rfl (by norm_num) 16 0 (by norm_num)
    (by norm_num) (by norm_num) 2 0
    (fun a r _ _ => by
      refine le_of_eq (Finset.sum_eq_zero fun F _ => ?_)
      have hF : F.card ≤ 2 := by
        have := Finset.card_le_univ F; simpa using this
      rw [ite_eq_right_iff.2 (fun h => absurd h (by omega)), mul_zero])
    16 (by norm_num) (by norm_num) (fun _ => by norm_num)

/-- **`exp_walkRHS_round` instantiated** on `parBig` with `a ≡ 1`, `c = M = 1`. -/
example (ℓ : LossSeq 2) :=
  exp_walkRHS_round parBig ℓ parBig_isLaw (by norm_num) parBig_bt (Ld := 0) (NE := 2) (Lt := 0) (by norm_num) le_rfl
    (fun _ a => ⟨a % 2, Nat.mod_lt _ (by norm_num)⟩)
    (fun _ a _ _ ha => by show a % 2 = a; exact Nat.mod_eq_of_lt ha)
    (fun _ a hj _ _ => by show 0 = _; simp at hj; omega)
    (ps := 1) (q := 0) (by norm_num) le_rfl le_rfl (by norm_num) (fun a b h => by simpa using h)
    (xmin := 1 / 106) (by norm_num) (fun _ => le_rfl) (by norm_num) le_rfl (by norm_num) 16 0 (by norm_num)
    (by norm_num) (by norm_num) 2 0
    (fun a r _ _ => by
      refine le_of_eq (Finset.sum_eq_zero fun F _ => ?_)
      have hF : F.card ≤ 2 := by
        have := Finset.card_le_univ F; simpa using this
      rw [ite_eq_right_iff.2 (fun h => absurd h (by omega)), mul_zero])
    16 (by norm_num) (by norm_num) (fun _ => by norm_num) (fun _ => 1) 1 1 (by norm_num)
    (fun j h1 h2 => by simp at h2; omega) le_rfl

/-- **`hrule_round` instantiated** on `parBig` with P0186's margin `Λ' ≡ −1` = the instance's margin (`hΛ` with
equality); the remaining argument is the retirement event of the record. -/
example (ℓ : LossSeq 2) (yy : Fin 2 → RC parBig) (T : ℕ) (ωs : Fin 2 → Bool)
    (φ : ℕ → ℕ → ℕ → Fin parBig.K → Fin 2 → Bool) (c : Fin 2) (e : ℕ) :=
  hrule_round parBig ℓ (by norm_num) (by norm_num) (Ld := 0)
    (fun r a => by
      have := Pool.P0062.levPR_le 0 ((a + 1) / 1 - 1)
      unfold Pool.P0085.levTh; simp only at this ⊢; omega)
    yy T ωs φ (fun _ _ => -1) (fun _ _ => le_rfl) c e

end Pool.P0207.Tests2
