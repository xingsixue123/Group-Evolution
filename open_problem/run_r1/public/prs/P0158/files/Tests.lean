import Pool.P0158.FreedV
import Pool.P0139.Tests

/-! Tests for the time-varying interval Freedman bounds. -/

namespace Pool.P0158.Tests

open Real Pool.P0092 Pool.P0092.Tests Pool.P0139 Pool.P0158

/-- Bridge control: P0139's test increment `pm` (`Incr fair pm 1`) is a constant-parameter `IncrV`. -/
theorem pm_incrV : IncrV fair pm (fun _ => 1) (fun _ => 1) := incrV_const fair pm Pool.P0139.Tests.incr_pm.1

/-- A four-sided fair die. -/
noncomputable def ν4 : PMF (Fin 4) :=
  PMF.ofFintype (fun _ => (1 : ENNReal) / 4) (by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num [ENNReal.div_eq_inv_mul]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num))

theorem ν4_apply (z : Fin 4) : (ν4 z).toReal = 1 / 4 := by simp [ν4, PMF.ofFintype_apply]

/-- A clock-determined observation count: rounds `0, 1` observe w.p. `1/4`, later rounds w.p. `1/2`. -/
def k (s : ℕ) : ℕ := if s < 2 then 1 else 2

/-- The importance-weighted estimate of a loss-`1` arm at rate `k s / 4`: `4/k s` when observed. -/
noncomputable def Ys : (s : ℕ) → (Fin (s + 1) → Fin 4) → ℝ :=
  fun s ω => if (ω (Fin.last s) : ℕ) < k s then 4 / (k s : ℝ) else 0

/-- The range / variance proxy `4 / k s` (4 on rounds 0, 1, then 2). -/
noncomputable def cs (s : ℕ) : ℝ := 4 / (k s : ℝ)

theorem k_pos (s : ℕ) : (0 : ℝ) < k s := by unfold k; split_ifs <;> norm_num

/-- **Time-varying instance**: the estimate is unbiased for the loss `1`, so its error satisfies `IncrV` with the
clock-determined `cs`. -/
theorem slot_incrV : IncrV ν4 (fun s ω => Ys s ω - (fun (_ : ℕ) (_ : Fin s → Fin 4) => (1 : ℝ)) s (Fin.init ω)) cs cs ∧
    ∀ s (ω : Fin s → Fin 4) z, -1 ≤ Ys s (Fin.snoc ω z) - 1 := by
  refine incrV_of_unbiased ν4 Ys (fun _ _ => 1) (c := cs) (fun s => ?_) (fun s ω z => ?_) (fun s ω z => ?_)
    (fun s ω => ?_) (fun _ _ => by norm_num) (fun _ _ => le_rfl)
  · unfold cs k; split_ifs <;> norm_num
  · unfold Ys; split_ifs <;> [exact (div_pos (by norm_num) (k_pos s)).le; exact le_rfl]
  · unfold Ys cs; split_ifs <;> [exact le_rfl; exact (div_pos (by norm_num) (k_pos s)).le]
  · simp only [Ys, Fin.snoc_last, ν4_apply, Fin.sum_univ_four]
    unfold k
    by_cases hs : s < 2
    · simp only [hs, if_true]; norm_num
    · simp only [hs, if_false]; norm_num

/-- Non-vacuity: the union bound applies with the canonical ranges `rmax1 cs`. -/
theorem slot_goodV (L : ℝ) (hL : 0 < L) (T : ℕ) (gate : (s : ℕ) → (Fin s → Fin 4) → Bool) :
    (∑ ω : Fin T → Fin 4, wgt ν4 ω *
        @ite ℝ (GoodV (fun s ω => Ys s ω - 1) gate cs (rmax1 cs) L T ω) (Classical.dec _) 0 1) ≤
      2 * ((T : ℝ) + 1) ^ 2 * Real.exp (-L) := by
  have h := prob_not_goodV ν4 (fun s ω => Ys s ω - 1) gate slot_incrV.1
    (fun s ω z => by
      have := slot_incrV.2 s ω z
      have hc : (1 : ℝ) ≤ cs s := by unfold cs k; split_ifs <;> norm_num
      linarith)
    (fun s => (div_pos (by norm_num) (k_pos s)).le) (rmax1 cs) (fun a b => rmax1_pos cs a b)
    (fun a b s h1 h2 => le_rmax1 cs h1 h2) hL T
  convert h

/-- **Negative control**: the event is not trivially true. Observed at round 0 (rate `1/4`): the error is
`4 − 1 = 3`, above the width `2√(4L) + 2·4·L = 0.48` at `L = 1/100`. -/
theorem not_goodV_example :
    ¬ GoodV (fun s ω => Ys s ω - 1) (fun _ _ => true) cs (rmax1 cs) (1 / 100) 1 (fun _ => (0 : Fin 4)) := by
  intro h
  have h1 := h 0 1 (by norm_num) le_rfl
  have hsum : runSum (gD (fun s ω => Ys s ω - 1) (fun _ _ => true) 0 1) 1 (fun _ => (0 : Fin 4)) = 3 := by
    simp only [runSum, gD, zero_add]
    rw [if_pos (by norm_num)]
    simp [Ys, k]; norm_num
  have hρ : rmax1 cs 0 1 = 4 := by
    unfold rmax1
    have : ((Finset.Ico 0 1).sup (fun s => Real.toNNReal (cs s)) : NNReal) = Real.toNNReal 4 := by
      simp [cs, k]
    rw [this, Real.coe_toNNReal _ (by norm_num)]; norm_num
  have hV : ∑ s ∈ Finset.Ico 0 1, cs s = 4 := by simp [cs, k]
  rw [hsum, hρ, hV] at h1
  unfold widV at h1
  have hs : Real.sqrt (4 * (1 / 100)) = 1 / 5 := by
    rw [show (4 : ℝ) * (1 / 100) = (1 / 5) ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  rw [hs] at h1; norm_num at h1

end Pool.P0158.Tests
