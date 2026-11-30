import Pool.P0256.Split
import Pool.P0239.Tests

/-! Tests for the split credit. -/

open Finset Pool.P0001 Pool.P0194 Pool.P0203 Pool.P0203.Tests Pool.P0223.Tests Pool.P0065

namespace Pool.P0256.Tests

/-- **The occupancy window bound is tight on P0223's two-thread instance.** The copy enters thread `1` at round `0` and
jumps into thread `0` at round `2` (`curT_jump`); its window `2 − E = 2` equals `Σ_{k ∈ [1, 1]} Bt(k−1) = Bt 0 = 2`
(`window_le_occ` with `j = 0`, `Θn = 1`). -/
theorem window_tight_par2 :
    curT par2.E par2.thr0 par2.D par2.Bt 0 1 = 1 ∧ curT par2.E par2.thr0 par2.D par2.Bt 0 2 = 0 ∧
      2 - par2.E 0 = ∑ k ∈ Finset.Icc (0 + 1) 1, par2.Bt (k - 1) := by
  refine ⟨curT_jump.1, curT_jump.2, ?_⟩
  simp [par2]

/-- **`credit_D_split` instantiates on `par2`** with thread `1` fine (all parameter hypotheses discharged; the
run-dependent ones — fits, ALG's guarantees — stay as hypotheses). -/
example (ℓ : LossSeq 2) (φ : ℕ → ℕ → ℕ → Fin par2.K → Fin 1 → Bool) (ω : ℕ → RC par2) (T : ℕ) (hT : 1 ≤ T)
    (hfit : ∀ t < T, Pool.P0176.Fits par2.Lv par2.sl (sp par2 ℓ ω (fun _ => true) φ t))
    (r : Fin 1 → ℕ → ℝ)
    (hint : ∀ a b, a ≤ b → b ≤ T →
      -Pool.P0154.isum (fun u => bPol par2 ℓ ω u - aPol par2 ℓ (fun _ => true) φ ω u) a b ≤
        0 + Pool.P0154.isum (fun _ => (0 : ℝ)) a b + 0 * Real.sqrt ((b : ℝ) - a))
    (hA : ∀ x t, t ≤ T → par2.E x < t → (∀ u, par2.E x ≤ u → u < t → x ∈ active par2 ℓ ω (fun _ => true) φ u) →
      Pool.P0154.isum (fun u => aPol par2 ℓ (fun _ => true) φ ω u) (par2.E x) t ≤
        Pool.P0154.isum (fun u => ℓr par2 ℓ u x) (par2.E x) t + r x t) :=
  Pool.P0256.credit_D_split par2 ℓ (fun _ => true) φ params_par2.1 params_par2.2.1 params_par2.2.2.1
    ω T hT layOK_par2 hfit rates_jump.1 rates_jump.2.1 (fun j => j = 1) (fun _ => 0) 0 0 (fun _ => le_rfl) le_rfl
    le_rfl hint r hA

/-- **`window_le_occ` instantiates on `par2`** (every epoch positive, every entry thread `≤ 1`). -/
example (ℓ : LossSeq 2) (φ : ℕ → ℕ → ℕ → Fin par2.K → Fin 1 → Bool) (ω : ℕ → RC par2) (T : ℕ)
    (hfit : ∀ t < T, Pool.P0176.Fits par2.Lv par2.sl (sp par2 ℓ ω (fun _ => true) φ t)) (j : Fin par2.D)
    {i : Fin 1 × ℕ} (hi : i ∈ Pool.P0223.Wj par2 ℓ (fun _ => true) φ params_par2.1 params_par2.2.1
      params_par2.2.2.1 ω T j) :=
  Pool.P0256.window_le_occ par2 ℓ (fun _ => true) φ params_par2.1 params_par2.2.1 params_par2.2.2.1 ω T
    layOK_par2 hfit (fun i => by show 0 < (if i = 0 then 2 else 1 : ℕ); split_ifs <;> norm_num) 1
    (fun _ => le_rfl) j hi

/-- **Joint satisfiability of `slot_expect_split`** on P0223's one-copy instance `parΛ`, every parameter hypothesis
discharged (path-dependent budgets `v ≡ 0`, slacks `r`), with the single thread fine. -/
example (ℓ : LossSeq 2) (φ : ℕ → ℕ → ℕ → Fin parΛ.K → Fin 1 → Bool) (rc₀ : RC parΛ) (T : ℕ) (hT : 1 ≤ T)
    (r : (ℕ → RC parΛ) → Fin 1 → ℕ → ℝ) :=
  Pool.P0256.slot_expect_split parΛ ℓ (fun _ => true) φ (by norm_num) (by norm_num)
    (fun _ _ => by norm_num) rc₀ (fun _ => True) Pool.P0228.Tests.isLaw_parΛ (by norm_num) T hT (L := 1) one_pos
    (by norm_num) layOK_parΛ (fun _ => by norm_num) (fun _ => by norm_num) (fun i j _ => le_of_eq (by congr 1))
    (by norm_num) (fun _ _ => by norm_num) (fun _ _ => 0) 0 0 (fun _ _ => le_rfl) le_rfl le_rfl r

/-- **`fine_le` instantiates on `par2`** with thread `1` fine (positive epochs, entry threads `≤ 1`); the fits stay a
hypothesis. -/
example (ℓ : LossSeq 2) (φ : ℕ → ℕ → ℕ → Fin par2.K → Fin 1 → Bool) (ω : ℕ → RC par2) (T : ℕ)
    (hfit : ∀ t < T, Pool.P0176.Fits par2.Lv par2.sl (sp par2 ℓ ω (fun _ => true) φ t)) :=
  Pool.P0256.fine_le par2 ℓ (fun _ => true) φ params_par2.1 params_par2.2.1 params_par2.2.2.1 ω T layOK_par2 hfit
    (fun j => (rates_jump.1 j).le) (fun i => by show 0 < (if i = 0 then 2 else 1 : ℕ); split_ifs <;> norm_num) 1
    (fun _ => le_rfl) (fun j => j = 1)

/-- **`probe_pathD_split` instantiates on `parΛ`** (every parameter hypothesis discharged, the single thread fine,
`v ≡ 0`, `ρ₀ = c = 0`); the run-dependent hypotheses (fits, the slot and `B̂` good events, ALG's guarantees) stay as
hypotheses. -/
example (ℓ : LossSeq 2) (φ : ℕ → ℕ → ℕ → Fin parΛ.K → Fin 1 → Bool) (rc0 : RC parΛ) (ω : ℕ → RC parΛ) (T : ℕ)
    (hT : 1 ≤ T)
    (hfit : ∀ t < T, Pool.P0176.Fits parΛ.Lv parΛ.sl (sp parΛ ℓ ω (fun _ => true) φ t))
    (hgS : ∀ x, Pool.P0158.GoodV (Pool.P0203.DS parΛ ℓ (fun _ => true) φ rc0 x)
      (Pool.P0203.gateS parΛ ℓ (fun _ => true) φ rc0 x) (Pool.P0203.rS parΛ x)
      (Pool.P0158.rmax1 (Pool.P0203.rS parΛ x)) 1 T (Pool.P0203.pre parΛ ω T))
    (hgB : Pool.P0158.GoodV (Pool.P0216.DB parΛ ℓ rc0) (fun _ _ => true) (fun _ => parΛ.cB)
      (Pool.P0158.rmax1 (fun _ => parΛ.cB)) 1 T (Pool.P0203.pre parΛ ω T))
    (hint : ∀ a b, a ≤ b → b ≤ T →
      -Pool.P0154.isum (fun u => bPol parΛ ℓ ω u - aPol parΛ ℓ (fun _ => true) φ ω u) a b ≤
        0 + Pool.P0154.isum (fun _ => (0 : ℝ)) a b + 0 * Real.sqrt ((b : ℝ) - a))
    (r : Fin 1 → ℕ → ℝ)
    (hA : ∀ x t, t ≤ T → parΛ.E x < t → (∀ u, parΛ.E x ≤ u → u < t → x ∈ active parΛ ℓ ω (fun _ => true) φ u) →
      Pool.P0154.isum (fun u => aPol parΛ ℓ (fun _ => true) φ ω u) (parΛ.E x) t ≤
        Pool.P0154.isum (fun u => ℓr parΛ ℓ u x) (parΛ.E x) t + r x t) :=
  Pool.P0256.probe_pathD_split parΛ ℓ (fun _ => true) φ (by norm_num) (by norm_num) (fun _ _ => by norm_num) rc0 ω
    T hT one_pos (by norm_num) layOK_parΛ (fun _ => by norm_num) (fun i j _ => le_of_eq (by congr 1)) (by norm_num)
    (fun _ _ => by norm_num) hfit hgS hgB (fun _ => True) (fun _ => 0) 0 0 (fun _ => le_rfl) le_rfl le_rfl hint r hA

/-- **Illustration (not a negative control):** the value of the shift term `S'·(Σ_{fine} x_j)·(ρ₀ + V[0,T) + c√T)`
that `restDsplit` charges when every thread is fine: on `parΛ` (`S' = 1`, `x = 1/2`) with `ρ₀ = 2`, `v ≡ 0`, `c = 0`
it is `1·(1/2)·2 = 1`. This is arithmetic only; it does not show that the term is necessary. -/
theorem shift_charged :
    (∑ j : Fin parΛ.D, (parΛ.sl j : ℝ)) * (∑ j ∈ univ.filter (fun _ : Fin parΛ.D => True), parΛ.xr j) *
      (2 + Pool.P0154.isum (fun _ => (0 : ℝ)) 0 5 + 0 * Real.sqrt 5) = 1 := by
  simp [parΛ, parL, Pool.P0154.isum, Pool.P0194.Tests.par]

end Pool.P0256.Tests
