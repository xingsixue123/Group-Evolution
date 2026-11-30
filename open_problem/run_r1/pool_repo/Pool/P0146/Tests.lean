import Pool.P0146.IX

/-! Tests for P0146: a negative control (the event can fail) and one-sidedness (underestimation is allowed). -/

open Pool.P0092 Pool.P0092.Tests Pool.P0139 Pool.P0146

namespace Pool.P0146.Tests

/-- The fair coin's `true` face as the observation event (mass 1/2). -/
def obsT : (s : ℕ) → (Fin s → Bool) → Bool → Bool := fun _ _ z => z

theorem obsMass_obsT (s : ℕ) (ω' : Fin s → Bool) : obsMass fair obsT s ω' = 1 / 2 := by
  simp [obsMass, obsT, fair, PMF.bernoulli_apply]

/-- Negative control: with `γ = 1/4` and a small `L = 1/10`, one observed round with loss 1 already overestimates by
`1/3 > L/(2γ) = 1/5`, so the one-sided good event fails on that path (it is not trivially true). -/
theorem not_ixGood_example :
    ¬ IXGood fair (fun _ _ => 1) obsT (1 / 4) (fun _ _ => true) (1 / 10) 1 (fun _ => true) := by
  intro h
  have h1 := h 0 1 (by norm_num) le_rfl
  have : runSum (gD (ixErr fair (fun _ _ => 1) obsT (1 / 4)) (fun _ _ => true) 0 1) 1 (fun _ => true) = 1 / 3 := by
    simp only [runSum, gD, ixErr, obsT, zero_add]
    rw [if_pos (by norm_num)]
    simp only [if_true, obsMass_obsT]; norm_num
  rw [this] at h1; norm_num at h1

/-- One-sidedness: on a path where the item is never observed, the IX estimate underestimates by the whole loss
(`−t`), and the good event still holds (only overestimation is controlled). -/
theorem ixGood_unobserved (t : ℕ) :
    IXGood fair (fun _ _ => 1) obsT (1 / 4) (fun _ _ => true) (1 / 10) t (fun _ => false) := by
  intro a b _ _
  have hle : ∀ t' (ω : Fin t' → Bool), (∀ i, ω i = false) →
      runSum (gD (ixErr fair (fun _ _ => 1) obsT (1 / 4)) (fun _ _ => true) a b) t' ω ≤ 0 := by
    intro t'; induction t' with
    | zero => intro ω _; simp [runSum]
    | succ t' ih =>
      intro ω hω
      simp only [runSum]
      have h1 := ih (Fin.init ω) (fun i => hω _)
      have h2 : gD (ixErr fair (fun _ _ => 1) obsT (1 / 4)) (fun _ _ => true) a b t' ω ≤ 0 := by
        unfold gD ixErr obsT; rw [hω (Fin.last t')]; simp; split_ifs <;> norm_num
      linarith
  have := hle t (fun _ => false) (fun _ => rfl)
  norm_num; linarith

end Pool.P0146.Tests
