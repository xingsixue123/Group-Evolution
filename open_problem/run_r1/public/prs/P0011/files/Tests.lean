import Pool.P0011.Hedge

/-!
# Sanity checks for `Pool.P0011` (Hedge)

* With zero losses, Hedge plays its prior (`prob_zeroLoss`).
* Two experts, expert `0` always loses and expert `1` never does: at round `0` the uniform-prior Hedge
  has expected loss `1/2` (`hedgeLoss_twoExperts_zero`), strictly more than the best expert's
  cumulative loss after one round (`0`), so the regret terms of `hedge_unif_regret_le` cannot be
  dropped (negative control); and the bound of `hedge_unif_regret_le` holds there.
-/

namespace Pool.P0011

open Finset

lemma prob_zeroLoss {ι : Type*} [Fintype ι] {ρ : ι → ℝ} (hρ1 : ∑ i, ρ i = 1) (η : ℝ) (t : ℕ)
    (i : ι) : prob ρ η (fun _ _ => 0) t i = ρ i := by
  simp [prob, weight, potential, cumL, hρ1]

/-- Expert `0` always has loss `1`, expert `1` always loss `0`. -/
def twoLoss : ℕ → Fin 2 → ℝ := fun _ i => if i = 0 then 1 else 0

lemma hedgeLoss_twoExperts_zero (η : ℝ) : hedgeLoss (unif (Fin 2)) η twoLoss 0 = 1 / 2 := by
  simp [hedgeLoss, prob, weight, potential, cumL, unif, twoLoss]

lemma twoExperts_regret_pos (η : ℝ) :
    cumL twoLoss 1 1 < ∑ t ∈ range 1, hedgeLoss (unif (Fin 2)) η twoLoss t := by
  simp [hedgeLoss_twoExperts_zero, cumL, twoLoss]

example (η : ℝ) (hη : 0 < η) (T : ℕ) :
    ∑ t ∈ range T, hedgeLoss (unif (Fin 2)) η twoLoss t ≤
      cumL twoLoss T 1 + Real.log 2 / η + η * T / 2 := by
  have h := hedge_unif_regret_le (ℓ := twoLoss) hη (fun t i => by unfold twoLoss; split_ifs <;> norm_num)
    (fun t i => by unfold twoLoss; split_ifs <;> norm_num) T 1
  simpa using h

end Pool.P0011
