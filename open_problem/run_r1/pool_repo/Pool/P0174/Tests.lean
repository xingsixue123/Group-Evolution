import Pool.P0174.RateProbe
import Pool.P0129.Tests

/-! Tests for the rate/unit-check probing-cost lemmas. -/

open Finset Real Pool.P0092 Pool.P0129 Pool.P0174

namespace Pool.P0174.Tests

/-- One-point coin. -/
noncomputable def ν1 : PMF Unit := PMF.pure ()

lemma ν1_toReal (z : Unit) : (ν1 z).toReal = 1 := by simp [ν1]

/-! ### A rate jump: the credit term is needed -/

/-- Always alive; gap `−1` in round `0` (ahead of the reference), `+1` afterwards; never hit in round `0`, always
hit afterwards. -/
def Pj : Probe Unit where
  alive _ _ := true
  g s _ := if s = 0 then -1 else 1
  hit s _ _ := decide (1 ≤ s)

/-- Its rate: `0` in round `0`, `1` afterwards. -/
noncomputable def rj (s : ℕ) (_ : Fin s → Unit) : ℝ := if 1 ≤ s then 1 else 0

theorem rate_Pj : HasRateV ν1 Pj rj := by
  intro s ω'
  simp only [Fintype.univ_punit, Finset.sum_singleton, ν1_toReal, one_mul, Pj, rj]
  by_cases h : 1 ≤ s <;> simp [h]

/-- Rate-weighted gap over rounds `0, 1`: `0·(−1) + 1·1 = 1`. -/
theorem rag_Pj : runSum (rag Pj rj) 2 (fun _ => ()) = 1 := by
  simp [runSum, rag, ag, Pj, rj]

/-- Final rate × final alive gap: `1·(−1 + 1) = 0`. -/
theorem final_Pj : rj 2 (fun _ => ()) * runSum (ag Pj) 2 (fun _ => ()) = 0 := by
  simp [runSum, ag, Pj, rj]

/-- **Negative control**: without the credit term Abel's bound fails (`1 > 0`). -/
theorem abel_needs_credit :
    ¬ (runSum (rag Pj rj) 2 (fun _ => ()) ≤ rj 2 (fun _ => ()) * runSum (ag Pj) 2 (fun _ => ())) := by
  rw [rag_Pj, final_Pj]; norm_num

/-- The credit term is exactly `1` (rate jump `1` times lead `1` after round `0`), and `abel_path` is tight. -/
theorem credit_Pj : runSum (crd Pj rj) 2 (fun _ => ()) = 1 := by
  simp [runSum, crd, ag, Pj, rj]

theorem abel_Pj_tight : runSum (rag Pj rj) 2 (fun _ => ()) =
    rj 2 (fun _ => ()) * runSum (ag Pj) 2 (fun _ => ()) + runSum (crd Pj rj) 2 (fun _ => ()) := by
  rw [rag_Pj, final_Pj, credit_Pj]; norm_num

/-- `abel_path` applied to it (positive instance). -/
example : runSum (rag Pj rj) 2 (fun _ => ()) ≤
    rj 2 (fun _ => ()) * runSum (ag Pj) 2 (fun _ => ()) + runSum (crd Pj rj) 2 (fun _ => ()) :=
  abel_path Pj rj 2 _

/-! ### Unit-end checks: the alive gap can exceed `Ψ` between checks -/

/-- Gap `1` per round, alive in rounds `0, 1, 2` (it is killed at the first unit end, `B = 3`, where its exact
estimate `3` is `≥ Λ = 1`). -/
def Pu : Probe Unit where
  alive s _ := decide (s ≤ 2)
  g _ _ := 1
  hit _ _ _ := true

theorem runSum_ag_Pu (t : ℕ) (ht : t ≤ 3) (ω : Fin t → Unit) : runSum (ag Pu) t ω = t := by
  induction t with
  | zero => simp [runSum]
  | succ t ih =>
    have h1 := ih (by omega) (Fin.init ω)
    have : t ≤ 2 := by omega
    have h2 : ag Pu t ω = 1 := by simp [ag, Pu, this]
    simp only [runSum]
    rw [h1, h2]; push_cast; ring

/-- `halive_unit` instantiated (good event `True`, `Ψ = 1`, `Λ = 1`, `W = 0`, exact estimate). -/
theorem halive_Pu : ∀ t (ω : Fin t → Unit), True → Pu.alive t ω →
    runSum (ag Pu) t ω ≤ (1 : ℝ) + (t % 3 : ℕ) :=
  halive_unit Pu 3 (by norm_num) (fun _ _ => True) (fun _ _ => 1)
    (fun t ω => runSum (ag Pu) (t + 1) ω) (fun _ _ => 1) (fun _ _ => 0)
    (fun _ _ _ _ => trivial) (fun _ _ _ => le_rfl)
    (by
      intro t ω z hc ha hp
      simp only [Pu, decide_eq_true_eq] at ha hp
      have : t = 2 := by omega
      subst this
      exfalso; omega)
    (by
      intro t ω z ha hp
      simp only [Pu, decide_eq_true_eq] at ha hp
      omega)
    (fun _ _ _ _ => by simp)
    (fun _ _ _ => by norm_num)
    (fun _ _ => by norm_num)
    (fun _ _ => le_rfl)

/-- **Negative control**: at `t = 2` the probe is alive with alive gap `2 > Ψ = 1`, so the per-round conclusion of
P0129's `halive_of_rule` (`≤ Ψ`) fails for unit-end checks; `halive_unit` gives `≤ Ψ + 2`. -/
theorem unit_gap_exceeds : Pu.alive 2 (fun _ => ()) ∧ (1 : ℝ) < runSum (ag Pu) 2 (fun _ => ()) := by
  refine ⟨by simp [Pu], ?_⟩
  rw [runSum_ag_Pu 2 (by norm_num)]; norm_num

/-! ### Constant rate: P0129's fair-coin probe -/

/-- P0129's `P0` (always alive, gap `1`, hit on `true` of a fair coin) has predictable rate `1/2`. -/
theorem rate_P0V : HasRateV Pool.P0092.Tests.fair Pool.P0129.Tests.P0 (fun _ _ => 1 / 2) := by
  intro s ω'
  have := Pool.P0129.Tests.rate_P0 s ω'
  simpa using this

end Pool.P0174.Tests

namespace Pool.P0174.Tests

/-! ### Positive control for the main theorem (unit length `B = 3`, non-constant rate) -/

/-- Like `Pu` (gap `1`, alive in rounds `0, 1, 2`), but hit only from round `1` on: its rate is `rj`
(`0` in round `0`, `1` afterwards), so the rate is not constant. -/
def Pv : Probe Unit where
  alive s _ := decide (s ≤ 2)
  g _ _ := 1
  hit s _ _ := decide (1 ≤ s)

theorem rate_Pv : HasRateV ν1 Pv rj := by
  intro s ω'
  simp only [Fintype.univ_punit, Finset.sum_singleton, ν1_toReal, one_mul, Pv, rj]
  by_cases h : 1 ≤ s <;> simp [h]

/-- **`probe_cost_le_rate` instantiated** with every hypothesis discharged: one-point coin, `x̄ = 1`, `T = 3`,
`B = 3`, good event `True`, `Ψ = Λ = 1`, `W = 0`, exact estimate. -/
theorem cost_Pv :
    Pool.P0129.expect ν1 3 (runSum (pc Pv) 3) ≤
      1 * Pool.P0129.expect ν1 3 (fun ω => if (fun (_ : ℕ) (_ : Fin _ → Unit) => True) 3 ω
        then (fun (_ : ℕ) (_ : Fin _ → Unit) => (1 : ℝ)) 3 ω + (3 : ℕ) else ((3 : ℕ) : ℝ)) +
        Pool.P0129.expect ν1 3 (runSum (crd Pv rj) 3) :=
  probe_cost_le_rate ν1 Pv rate_Pv (fun s _ => by unfold rj; split_ifs <;> norm_num)
    (fun s _ => by unfold rj; split_ifs <;> norm_num) 3 3 (by norm_num)
    (fun _ _ => True) (fun _ _ => 1)
    (fun t ω => runSum (ag Pv) (t + 1) ω) (fun _ _ => 1) (fun _ _ => 0)
    (fun _ _ _ _ => trivial) (fun _ _ _ => le_rfl)
    (by
      intro t ω z hc ha hp
      simp only [Pv, decide_eq_true_eq] at ha hp
      exfalso; omega)
    (by
      intro t ω z ha hp
      simp only [Pv, decide_eq_true_eq] at ha hp
      omega)
    (fun _ _ _ _ => by simp)
    (fun _ _ _ => by norm_num)
    (fun _ _ => by norm_num)
    (fun _ _ => by simp [Pv])

end Pool.P0174.Tests
