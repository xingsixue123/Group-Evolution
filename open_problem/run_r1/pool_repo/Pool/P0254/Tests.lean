import Pool.P0254.AlgPG
import Pool.P0243.Tests

/-! Tests for the expectation step of ALG's term. -/

namespace Pool.P0254.Tests

open Finset Pool.P0194 Pool.P0194.Tests Pool.P0212 Pool.P0210

local notation "RS" => Pool.P0225.ρStar 1 1 2 1 1 (1 / 4) (1 / 2)

local notation "QA" => Pool.P0225.withAlgG par 1 1 2 1 1 (1 / 4) RS

/-- **Joint-satisfiability check of `algTerm_alg_le`** (not an informative regime) on P0194's `par` with the `ρ⋆` ALG
at `T = 2`, `κ = 1/2` (P0240's `htrue` trade-off parameter inside `vOK`/`Cb`), with the event "every thread fits" and
the trivial pathwise bound `R = T` (ALG's excess over arm `i` is `≤ T`, and `vOK ≥ 0`). Every hypothesis is
discharged; with `R = T` the conclusion is no better than the trivial `algTerm ≤ wE·T` plus the budget. -/
example (ℓ : Pool.P0001.LossSeq 2) (ωs : Fin 1 → Bool) (φ : ℕ → ℕ → ℕ → Fin (QA).K → Fin 1 → Bool)
    (rc0 : RC (QA)) (i : Fin 2) :=
  algTerm_alg_le par 1 1 2 1 1 (1 / 4) RS ℓ ωs φ rc0 2 Pool.P0207.Tests.par_isLaw (by decide) zero_le_one
    (by norm_num) (by norm_num) one_pos le_rfl (κ := 1 / 2) (by norm_num) (by norm_num) i
    (fun ω => ∀ t < 2, Pool.P0176.Fits (QA).Lv (QA).sl (sp (QA) ℓ (extR (QA) rc0 ω) ωs φ t)) (fun _ h => h)
    (fun _ => 2) (fun ω _ => by
      have h1 : ∑ u ∈ range 2, (aPol (QA) ℓ ωs φ (extR (QA) rc0 ω) u - ((ℓ u i).toNat : ℝ)) ≤ 2 := by
        calc _ ≤ ∑ _u ∈ range 2, (1 : ℝ) := Finset.sum_le_sum fun u _ => by
              have := Pool.P0228.aPol_le_one (QA) ℓ ωs φ (extR (QA) rc0 ω) u
              have : (0 : ℝ) ≤ ((ℓ u i).toNat : ℝ) := Nat.cast_nonneg _
              linarith
          _ = 2 := by simp
      have h2 : 0 ≤ ∑ u ∈ range 2, Pool.P0243.vOK par 1 1 2 1 1 (1 / 4) RS ℓ ωs φ rc0 2 (1 / 2) (extR (QA) rc0 ω) u :=
        Finset.sum_nonneg fun u _ => Pool.P0243.vOK_nonneg par 1 1 2 1 1 (1 / 4) RS ℓ ωs φ rc0 2 zero_le_one _ _ u
      linarith)

/-- **Chaining `walk_to_vOK` into `algTerm_alg_le`** (instantiation check) with a NON-sure event: `G` = "every
thread fits and round 0's coin is `rc0`". The pathwise hypothesis is produced by `walk_to_vOK` from a bound in
P0242's walk form `Σ_{u<T}(aPt − gT − ((η/2)·VR + slT)) ≤ RHS` (here the trivial `RHS = T`, since `aPt ≤ 1`,
`gT ≥ 0`, `VR ≥ 0`, `slT ≥ 0`), as the route from P0242's per-run walk bound would. -/
example (ℓ : Pool.P0001.LossSeq 2) (ωs : Fin 1 → Bool) (φ : ℕ → ℕ → ℕ → Fin (QA).K → Fin 1 → Bool)
    (rc0 : RC (QA)) (i : Fin 2) :=
  algTerm_alg_le par 1 1 2 1 1 (1 / 4) RS ℓ ωs φ rc0 2 Pool.P0207.Tests.par_isLaw (by decide) zero_le_one
    (by norm_num) (by norm_num) one_pos le_rfl (κ := 1 / 2) (by norm_num) (by norm_num) i
    (fun ω => (∀ t < 2, Pool.P0176.Fits (QA).Lv (QA).sl (sp (QA) ℓ (extR (QA) rc0 ω) ωs φ t)) ∧
      ω ⟨0, by norm_num⟩ = rc0) (fun _ h => h.1)
    (fun _ => 2) (fun ω _ => by
      refine walk_to_vOK par 1 1 2 1 1 (1 / 4) RS ℓ ωs φ rc0 2 (extR (QA) rc0 ω) (1 / 2) i 2 ?_
      calc _ ≤ ∑ _u ∈ range 2, (1 : ℝ) := Finset.sum_le_sum fun u hu => by
            have hu' : u < 2 := Finset.mem_range.1 hu
            have h1 : Pool.P0242.aPt par 1 1 2 1 1 (1 / 4) RS ℓ (extR (QA) rc0 ω) ωs φ 2 u ≤ 1 := by
              unfold Pool.P0242.aPt; rw [if_pos hu']
              exact Pool.P0228.aPol_le_one (QA) ℓ ωs φ (extR (QA) rc0 ω) u
            have h2 : 0 ≤ Pool.P0226.gT ℓ 2 i u := by
              unfold Pool.P0226.gT; split_ifs <;> positivity
            have h3 := Pool.P0243.VR_nonneg par 1 1 2 1 1 (1 / 4) RS ℓ ωs φ 2 (extR (QA) rc0 ω) u
            have h4 := Pool.P0242.slT_nonneg par 1 1 2 1 1 (1 / 4) RS ℓ (extR (QA) rc0 ω) ωs φ 2 rc0 (1 / 2) u
            nlinarith
        _ = 2 := by simp)

/-- **`algTerm_le` with the sure event** (`G = True`, `R` = ALG's excess itself, `V = 0`): the bound is an equality
case of `algTerm_eq` (positive control of the reduction to one expectation over `T` round coins). -/
example (ℓ : Pool.P0001.LossSeq 2) (ωs : Fin 1 → Bool) (φ : ℕ → ℕ → ℕ → Fin par.K → Fin 1 → Bool) (rc0 : RC par)
    (i : Fin 2) :=
  algTerm_le par ℓ ωs φ rc0 Pool.P0207.Tests.par_isLaw (by decide) 2 i (fun _ => True)
    (fun ω => ∑ u ∈ range 2, (aPol par ℓ ωs φ (extR par rc0 ω) u - ((ℓ u i).toNat : ℝ))) (fun _ _ => 0)
    (fun _ _ => by simp)

end Pool.P0254.Tests
