import Pool.P0112.FOAsm

/-! Tests for P0112: the hypotheses of `run_bound_FO_closed` are satisfiable (zero losses). -/

namespace Pool.P0112.Tests

open Pool.P0065 Pool.P0095

variable {ι : Type*} [LinearOrder ι] [Fintype ι] (E thr0 : ι → ℕ) (θ : ℝ) (R K D Lv : ℕ) (Bt : ℕ → ℕ)
  (lev : ℕ → ℕ → ℕ) (s : ℕ) (occ : Finset ι → Fin s → Option ι) (ωs : ι → Bool)
  (φ : ℕ → ℕ → ℕ → Fin K → ι → Bool) (y : ℕ → Fin s)

/-- With zero losses every realized estimate is `0`. -/
theorem Chat_zero (x : ι) : ∀ t, Chat E thr0 θ R K D Lv Bt lev s (fun _ _ => 0) occ ωs φ y x t = 0
  | 0 => rfl
  | t + 1 => by rw [Chat_succ, Chat_zero x t]; simp

/-- **Positive control.** `run_bound_FO_closed` applies with zero losses, the zero learner, `g = 0`,
`α = β = Bep = θ = 0`, `R = 1` and no record error (`za = zb = 0`): all its hypotheses (`hA`, `hBep`, `hz`) hold. -/
example (hB : BtHyp D Bt) (hLv : 0 < Lv) (hlev : ∀ r a, lev r a + 1 < Lv) {T : ℕ} (hT : Bt 0 ∣ T)
    (cstar : ℕ → ℕ → ι) (hE : ∀ j a, j ≤ D - 1 → Bt j ∣ a → a < T → E (cstar j a) = a)
    (hthr : ∀ j a, j ≤ D - 1 → Bt j ∣ a → a < T → thr0 (cstar j a) = j) : True := by
  have := run_bound_FO_closed (θ := 0) (R := 1) (lev := lev) hB hLv hlev hT s (fun _ _ => 0) cstar hE hthr ωs φ y
    (fun _ => 0) 0 0 0 le_rfl le_rfl le_rfl le_rfl le_rfl
    (fun f a b _ _ => by simp [Chat_zero])
    (fun _ => 0) (fun _ => by norm_num) 0 0 le_rfl le_rfl
    (fun τ r e _ _ _ _ => by unfold recData; split_ifs <;> simp [Chat_zero])
  trivial

end Pool.P0112.Tests
