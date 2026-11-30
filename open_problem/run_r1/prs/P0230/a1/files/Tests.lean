import Pool.P0230.Corr

namespace Pool.P0230.Tests

open Pool.P0230 Pool.P0212 Pool.P0089 Real Finset

/-- Positive control: at the start with no active copy the twin puts all mass on the meta-arm. -/
theorem pmargT_t0 (η ε : ℝ) (L G : ℕ) : pmargT η ε L G (t0 : TS (Fin 1)) ∅ none = 1 := by
  have hm : ∀ ℓ, mwT η ε G (t0 : TS (Fin 1)) none ℓ = 1 := by
    intro ℓ; simp [mwT, lwOf, t0]
  have hP : Pk (∅ : Finset (Fin 1)) = {none} := by simp [Pk]
  have hpos : (0 : ℝ) < L + 1 := by positivity
  simp only [pmargT, mAT, hP, Finset.mem_singleton, if_true, Finset.sum_singleton, hm, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  push_cast
  exact div_self hpos.ne'

/-- Negative control: an inactive copy has twin marginal `0`. -/
theorem pmargT_inactive (η ε : ℝ) (L G : ℕ) (τ : TS (Fin 2)) :
    pmargT η ε L G τ {0} (some 1) = 0 := by
  simp [pmargT, Pk]

/-- The correspondence at the start (instance of `pmargT_eq`, all hypotheses discharged). -/
example (η ε : ℝ) (L G : ℕ) (hG : 0 < G) (V : Finset (Fin 1)) :
    pmargT η ε L G (t0 : TS (Fin 1)) V = pmarg η L (s0A : AState (Fin 1)) V :=
  pmargT_eq hG inv_s0A rel_s0A (fun u hu => by simp [s0A] at hu) (by simp [s0A])

/-- One exploitation round from the start keeps the invariants and the relation (instances of `inv_upd`,
`rel_upd` with `ε = 1/8`, `G = 1`). -/
example (V : Finset (Fin 1)) (d : Fin 1) (ch : Option (Fin 1)) (bit : Bool) :
    Inv 1 (1 / 8) 1 1 (Pool.P0225.updAG 1 1 1 1 1 (1 / 4) (Pool.P0225.ρStar 1 1 1 1 1 (1 / 4) (1 / 8))
      (s0A : AState (Fin 1)) V d ch bit) ∧
    Rel 1 (1 / 8) 1 1 (Pool.P0225.updAG 1 1 1 1 1 (1 / 4) (Pool.P0225.ρStar 1 1 1 1 1 (1 / 4) (1 / 8))
      (s0A : AState (Fin 1)) V d ch bit) (updT 1 (1 / 8) 1 1 1 1 (1 / 4) t0 V ch bit) :=
  ⟨inv_upd one_pos inv_s0A rel_s0A (fun u hu => by simp [s0A] at hu) (by simp [s0A]),
    rel_upd one_pos inv_s0A rel_s0A (fun u hu => by simp [s0A] at hu) (by simp [s0A])⟩

/-- Negative control: a state whose first perturbation is positive is NOT a self-rounding state (`Inv` fails),
since the self-rounding perturbation is `≤ 0`. -/
theorem not_inv_pos : ¬ Inv 1 (1 / 8) 0 1 (⟨1, fun _ _ => 0, fun _ _ => true, fun _ => 1⟩ : AState (Fin 1)) := by
  intro h
  have h1 := h.self 0 (by norm_num)
  have key : ∀ (w : Spec (Option (Fin 1)) 0 → ℝ) (a : Spec (Option (Fin 1)) 0 → Bool)
      (c' : Spec (Option (Fin 1)) 0 → ℝ), (∀ j, 0 < w j) → (∀ j, a j = true → 0 ≤ c' j) →
      Pool.P0225.selfRho (1 / 8) w a 1 c' ≤ 0 :=
    fun w a c' hw hc => (Pool.P0225.selfRho_mem (by norm_num) hw (by norm_num) hc).2
  have h2 : (⟨1, fun _ _ => 0, fun _ _ => true, fun _ => 1⟩ : AState (Fin 1)).ρ 0 ≤ 0 := by
    rw [h1]
    exact key _ _ _ (pw_pos (fun _ => one_pos) 0) (fun j _ => by unfold specLoss cR; positivity)
  norm_num at h2

end Pool.P0230.Tests
