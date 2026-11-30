import Pool.P0275.Margins

/-! Tests for the clock-determined margins. -/

namespace Pool.P0275.Tests

open Pool.P0275

/-- Per-thread bounds `5, 1, 3` on threads `0, 1, 2` (not monotone). -/
noncomputable def B3 (j : ℕ) : ℝ := if j = 0 then 5 else if j = 1 then 1 else 3

/-- `Λbar` is the running maximum over finer threads: thread 1 sees `max 1 3 = 3`, not its own bound `1`. -/
theorem Λbar_B3_1 : Λbar 3 B3 1 = 3 := by
  unfold Λbar
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun j hj => ?_
    simp only [Finset.mem_Icc] at hj
    unfold B3; split_ifs <;> first | (exfalso; omega) | norm_num
  · exact le_trans (by unfold B3; norm_num) (Finset.le_sup' B3 (by simp : (2 : ℕ) ∈ Finset.Icc (min 1 (3 - 1)) (3 - 1)))

/-- Threads beyond `D − 1` are clipped: `Λbar 3 B3 7 = B3 2`. -/
theorem Λbar_B3_clip : Λbar 3 B3 7 = 3 := by
  unfold Λbar
  have : Finset.Icc (min 7 (3 - 1)) (3 - 1) = {2} := by decide
  simp only [this, Finset.sup'_singleton]; unfold B3; norm_num

theorem Λbar_B3_0 : Λbar 3 B3 0 = 5 := by
  unfold Λbar
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun j _ => ?_
    unfold B3; split_ifs <;> norm_num
  · exact le_trans (by unfold B3; norm_num) (Finset.le_sup' B3 (by simp : (0 : ℕ) ∈ Finset.Icc (min 0 (3 - 1)) (3 - 1)))

/-- Record margins that grow with the age but are capped at a per-thread lifetime (`m ≤ 2`). -/
noncomputable def Λr3 (j m : ℕ) : ℝ := (min m 2 : ℕ) + B3 j - 2

theorem Λr3_le (j m : ℕ) : Λr3 j m ≤ B3 j := by
  unfold Λr3; have : ((min m 2 : ℕ) : ℝ) ≤ 2 := by exact_mod_cast min_le_right m 2
  linarith

/-- Both requirements jointly, on any process (here instantiated through `withMarg_hyps`). -/
example {n : ℕ} {ι : Type} [LinearOrder ι] [Fintype ι] (P : Pool.P0194.ParD n ι) :
    ∀ x c, (withMarg P Λr3).E x ≤ c → (withMarg P Λr3).Λ x c ≤
      Λbar P.D B3 (Pool.P0065.curT (withMarg P Λr3).E (withMarg P Λr3).thr0 (withMarg P Λr3).D (withMarg P Λr3).Bt x
        (c + 1)) :=
  (withMarg_hyps P Λr3 B3 Λr3_le).2.1

/-- The margins really depend on the round: on a copy entering at round 0 in thread 0 of a 1-thread process, the
margin at round `u` is `Λr3 0 (u + 1)`, which is `4, 5, 5, …`. -/
theorem margOf_values (u : ℕ) :
    margOf (fun _ : Fin 1 => 0) (fun _ => 0) 1 (fun _ => 1) Λr3 0 u = ((min (u + 1) 2 : ℕ) : ℝ) + 3 := by
  unfold margOf Λr3 B3
  simp; ring

/-- `ΛbarP` meets the three margin hypotheses of P0255's `restD2_le` (`hΛ0`, `hΛa`, `hΛn`) for `margP`, jointly, and the
process margins are nonnegative (P0255's margin-level `hΛ0` of `probe_pathD2` and its consumers). -/
example {n : ℕ} {ι : Type} [LinearOrder ι] [Fintype ι] (P : Pool.P0194.ParD n ι) (η : ℝ) (L N G : ℕ) (γ wE : ℝ)
    (ρG : Pool.P0212.AState ι → Finset ι → Option ι → Bool → ℝ) (T Θn : ℕ) (hη : 0 < η) (hγ : 0 < γ) (hwE : 0 < wE)
    (hcB : 0 ≤ P.cB) (hθ : 0 ≤ P.θ) :
    let Q := Pool.P0225.withAlgG (margP P η L N G γ wE ρG T 0 1 1 1 1 1 1 1 1 1 1 1 Θn) η L N G γ wE ρG
    let Λb := ΛbarP P η L N G γ wE ρG T 0 1 1 1 1 1 1 1 1 1 1 1 Θn
    (∀ i, 0 ≤ Λb i) ∧ (∀ i i', i ≤ i' → Λb i' ≤ Λb i) ∧
      (∀ x c, Q.E x ≤ c → Q.Λ x c ≤ Λb (Pool.P0065.curT Q.E Q.thr0 Q.D Q.Bt x (c + 1))) ∧
      (∀ x c, 0 ≤ Q.Λ x c) :=
  ⟨ΛbarP_nonneg P η L N G γ wE ρG T Θn hη le_rfl hγ hwE zero_le_one zero_le_one zero_le_one zero_le_one one_pos
      one_pos zero_le_one hθ,
    ΛbarP_anti P η L N G γ wE ρG T _ _ _ _ _ _ _ _ _ _ _ _ Θn,
    margP_hΛn P η L N G γ wE ρG T Θn hcB zero_le_one zero_le_one zero_le_one,
    margP_Λ_nonneg P η L N G γ wE ρG T Θn hη le_rfl hγ hwE zero_le_one zero_le_one zero_le_one zero_le_one one_pos
      one_pos zero_le_one hθ⟩

end Pool.P0275.Tests
