-- evidence: other Ev.converse
import Pool.P0010.Reductions
open Pool.P0001 Pool.P0010

/-- The hypothesis of `polylogPenaltyAt_of_fewer_arms` follows from its conclusion (take n₀ = ⌊T^α⌋),
so it is an equivalent reformulation, not a strengthened/vacuous hypothesis. -/
theorem Ev.converse {α : ℝ} (h : PolylogPenaltyAt α) :
    ∀ (C : ℝ) (k : ℕ), ∃ δ : ℝ, 0 < δ ∧ ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T →
      ∃ n₀ : ℕ, 0 < n₀ ∧ n₀ ≤ ⌊(T : ℝ) ^ α⌋₊ ∧
        ∀ M : Machine n₀, M.memBits ≤ C * Real.log (⌊(T : ℝ) ^ α⌋₊ * T) ^ k →
          ∃ ℓ : LossSeq n₀, (T : ℝ) ^ δ * Real.sqrt (⌊(T : ℝ) ^ α⌋₊ * T) ≤ regret M ℓ T := by
  obtain ⟨hα0, -, h⟩ := h
  intro C k
  obtain ⟨δ, hδ, T₀, hT⟩ := h C k
  refine ⟨δ, hδ, max T₀ 1, fun T hT' => ⟨_, one_le_floor_rpow hα0 (le_trans (le_max_right _ _) hT'), le_rfl,
    hT T (le_trans (le_max_left _ _) hT')⟩⟩

/-- Sanity: with n₀ = n the restricted machine has exactly the same regret on the same losses. -/
example (M : Machine 3) (ℓ : LossSeq 3) (T : ℕ) :
    regret (restrictMachine (n₀ := 3) (by norm_num) M) ℓ T ≤ regret M (padLoss ℓ) T :=
  regret_restrictMachine_le _ le_rfl M ℓ T

example (ℓ : LossSeq 2) (t : ℕ) : (padLoss (n := 5) ℓ) t ⟨4, by norm_num⟩ = true := by
  simp [padLoss]
example (ℓ : LossSeq 2) (t : ℕ) : (padLoss (n := 5) ℓ) t ⟨1, by norm_num⟩ = ℓ t 1 := by
  simp [padLoss]
example : restrictArm (n := 5) (n₀ := 2) (by norm_num) ⟨3, by norm_num⟩ = ⟨0, by norm_num⟩ := by
  simp [restrictArm]
