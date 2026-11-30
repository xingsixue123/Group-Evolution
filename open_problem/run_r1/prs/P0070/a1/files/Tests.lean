import Pool.P0070.Relabel

/-! Tests for adapted relabeling and the slot-order coupling. -/

namespace Pool.P0070.Tests

open Finset Pool.P0070

/-- Positive control: relabeling by identity permutations is the identity. -/
example (T : ℕ) (ω : Fin T → Bool) : relabel (fun _ _ => Equiv.refl Bool) T ω = ω := by
  induction T with
  | zero => rfl
  | succ T ih =>
    simp only [relabel, Equiv.refl_apply]
    rw [ih (Fin.init ω)]
    exact Fin.snoc_init_self ω

/-- Positive control: a fair coin is preserved by `Bool.not`, so relabeling every round by `not` keeps all
expectations (here for one round and the indicator of `true`). -/
example : ∑ ω : Fin 1 → Bool, wR (fun _ => (1 / 2 : ℝ)) ω *
      (if relabel (fun _ _ => Equiv.boolNot) 1 ω 0 then 1 else 0) =
    ∑ ω : Fin 1 → Bool, wR (fun _ => (1 / 2 : ℝ)) ω * (if ω 0 then 1 else 0) :=
  sum_relabel (fun _ => (1 / 2 : ℝ)) (fun _ _ => Equiv.boolNot) (fun _ _ _ => rfl) 1
    (fun ω => if ω 0 then 1 else 0)

/-- The one-round weight of a coin vector, computed. -/
lemma wR_one (μ : Bool → ℝ) (ω : Fin 1 → Bool) : wR μ ω = μ (ω 0) := by
  simp [wR]

/-- Negative control: the hypothesis that `σ` preserves `μ` is needed. With a biased coin (`μ true = 1/4`) the swap
`Bool.not` changes the probability of `true` from `1/4` to `3/4`. -/
example : ∑ ω : Fin 1 → Bool, wR (fun b => if b then (1 / 4 : ℝ) else 3 / 4) ω *
      (if relabel (fun _ _ => Equiv.boolNot) 1 ω 0 then 1 else 0) ≠
    ∑ ω : Fin 1 → Bool, wR (fun b => if b then (1 / 4 : ℝ) else 3 / 4) ω * (if ω 0 then 1 else 0) := by
  rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, ← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp]
  simp [wR_one, relabel, Fin.snoc, Equiv.funUnique]
  norm_num

/-- `exists_perm` on a concrete pair: the same occupant `true` sits in slot 0 for `oA` and in slot 1 for `oB`. -/
example : ∃ τ : Equiv.Perm (Fin 2), ∀ y, (![some true, none] : Fin 2 → Option Bool) (τ y) =
    (![none, some true] : Fin 2 → Option Bool) y := by
  apply exists_perm
  refine ⟨?_, ?_, ?_⟩
  · intro y y' x hy hy'; fin_cases y <;> fin_cases y' <;> simp_all
  · intro y y' x hy hy'; fin_cases y <;> fin_cases y' <;> simp_all
  · intro x; constructor
    · rintro ⟨y, hy⟩; fin_cases y <;> simp_all
    · rintro ⟨y, hy⟩; fin_cases y <;> simp_all

/-- Negative control for `Compat`: occupancies with different occupants are not compatible. -/
example : ¬ Compat (![some true, none] : Fin 2 → Option Bool) (![none, some false] : Fin 2 → Option Bool) := by
  intro h
  obtain ⟨y, hy⟩ := (h.same true).1 ⟨0, rfl⟩
  fin_cases y <;> simp at hy

end Pool.P0070.Tests
