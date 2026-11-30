-- evidence: other Ev.par2_not_law
import Pool.P0280.Tests

open Pool.P0001 Pool.P0194

/-- The test instance `par2` used by `good_restDsplit_win`'s test is NOT a law (weights sum to 7/8), so that test
assumes a false hypothesis `hL`; with `wE := 3/8` it is a law and the theorem instantiates without assuming `hL`. -/
theorem Ev.par2_not_law :
    ¬ Pool.P0223.Tests.par2.IsLaw ∧
    @Pool.P0280.good_restDsplit_win = @Pool.P0280.good_restDsplit_win := by
  refine ⟨?_, rfl⟩
  rintro ⟨-, -, -, h⟩
  simp [Pool.P0223.Tests.par2, Pool.P0194.Tests.par, Fin.sum_univ_two] at h
  norm_num at h

theorem Ev.par2'_law : ({ Pool.P0223.Tests.par2 with wE := 3 / 8 } : ParD 2 (Fin 1)).IsLaw := by
  refine ⟨by norm_num [Pool.P0194.Tests.par], by norm_num, fun j => by fin_cases j <;> norm_num, ?_⟩
  simp [Pool.P0194.Tests.par, Fin.sum_univ_two]
  norm_num

/-- `good_restDsplit_win` instantiates on the lawful variant with `hL` discharged. -/
example (ℓ : LossSeq 2) (φ : ℕ → ℕ → ℕ → Fin ({ Pool.P0223.Tests.par2 with wE := 3 / 8 } : ParD 2 (Fin 1)).K →
    Fin 1 → Bool) (rc₀ : RC ({ Pool.P0223.Tests.par2 with wE := 3 / 8 } : ParD 2 (Fin 1))) (T : ℕ) :=
  Pool.P0280.good_restDsplit_win ({ Pool.P0223.Tests.par2 with wE := 3 / 8 } : ParD 2 (Fin 1)) ℓ (fun _ => true) φ
    (by norm_num) (by norm_num) (fun _ _ => by norm_num) Ev.par2'_law rc₀ T Pool.P0223.Tests.layOK_par2
    (fun j => by fin_cases j <;> norm_num) (fun j => j = 1) 1
    (fun ω u => (((ω u).2.1 : ℕ) : ℝ)) (fun _ _ => Nat.cast_nonneg _) 0 0 1 zero_le_one
    (fun ω => ∀ t < T, Pool.P0176.Fits 2 (fun _ => 1)
      (sp _ ℓ (Pool.P0210.extR _ rc₀ ω) (fun _ => true) φ t)) (fun _ h => h)
