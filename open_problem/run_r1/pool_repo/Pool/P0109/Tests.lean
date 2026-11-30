import Pool.P0109.GoodFO

/-! Tests for P0109: the hypotheses of `prob_members_large_FO` are jointly satisfiable on a concrete instance. -/

namespace Pool.P0109.Tests

open Pool.P0065 Pool.P0073 Pool.P0095

/-- **Positive control.** `prob_members_large_FO` applies with two copies, one thread (`Bt ≡ 1`), two levels
(`lev ≡ 0`), `s = 3` slots, unit losses, `NE = 2`, `R = 1`, `K = 10`, `θ = s·NE = 6`, `M0 = S = 16`, `p = 0`,
`ps = 1/2`, `s0 = 2 = |ι|` (so `δs = 0`). Here `ρ (S + s0 + D·Lv·S) = (3/4)^10 · 50 ≤ 16`.
This is a **satisfiability check only**: with `p = 0` and `kk = 0`, `delta 2 0 1 0 16 ≈ 7.6`, so the proved failure
bound `NE·D·δs + NE·D·(Lt+1)·K·delta` is `≈ 152 > 1` and the conclusion is vacuous here. No test exhibits an
admissible configuration in which the bound is `< 1` (that needs P0042's regime, e.g. via P0079's `delta_le`). -/
example (occ : Finset (Fin 2) → Fin 3 → Option (Fin 2)) (y : ℕ → Fin 3) : True := by
  have hB : BtHyp 1 (fun _ => 1) := ⟨by norm_num, fun _ => by norm_num, fun r hr => by omega, rfl⟩
  have := prob_members_large_FO (fun _ : Fin 2 => 0) (fun _ => 0) 6 1 10 1 2 (fun _ => 1) (fun _ _ => 0) 3
    (fun _ _ => 1) occ y (NE := 2) (Lt := 0) 16 0 (ps := 1 / 2) (p := 0) ⟨by norm_num, by norm_num⟩ le_rfl
    (by norm_num) (fun _ _ _ => le_rfl) hB (by norm_num) (fun _ _ => by norm_num) (fun _ _ => by norm_num)
    (fun _ _ => le_rfl) le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ _ _ _ => le_rfl) 2 0
    (fun a r _ _ => by
      refine le_of_eq (Finset.sum_eq_zero fun F hF => ?_)
      have : F.card ≤ 2 := (Finset.card_le_card (Finset.mem_powerset.1 hF)).trans
        ((Finset.card_le_univ _).trans (by simp))
      simp [show ¬ (2 < F.card) by omega])
    16 le_rfl (by norm_num) (by norm_num)
  trivial

/-- The deterministic count applies to any pools (here: empty pools, no samples). -/
example (E thr0 : Fin 2 → ℕ) (ωs : Fin 2 → Bool) :
    ((members 1 2 (startPools E thr0 1 2 (fun _ => 1) ωs 0 (fun _ _ => ∅))).card : ℝ) ≤
      ((1 : ℕ) : ℝ) * (0 + ((2 - 1 : ℕ) : ℝ) * 0) + ((1 : ℕ) : ℝ) * ((2 : ℕ) : ℝ) :=
  members_startPools_card_le E thr0 1 2 (fun _ => 1) ωs 0 (fun _ _ => ∅) 2 0 0 (fun _ _ _ => by simp)
    (fun _ => by simp)
    (fun r _ _ => (Finset.card_le_univ _).trans (by simp))

end Pool.P0109.Tests
