import Pool.P0175.ProbeRate
import Pool.P0129.Tests

/-!
# Tests for P0175

* `P3`: always alive, gap `1`, clock rate `0, 1/2, 1/2, …` (`rate_P3`, `mono_x3`): the identity gives the exact
  expected cost `(T−1)/2` (`cost_P3`); negative control `cost_P3_ne_const`: the constant-rate formula with the final
  rate (`1/2·T`) is wrong at `T = 1`.
* `P4`: ahead of the reference in round 0 (gap `−1`, rate 0), behind in round 1 (gap `1`, rate `1/2`):
  `credit_needed` computes, on every path, rated gap `1/2`, final-rate term `0`, credit `1/2`: the credit term of
  `runSum_rag_le` is necessary and attained.
* `probe_cost_leP_P3`: `probe_cost_leP`'s hypotheses are jointly satisfiable (on `P3`, good event `True`,
  `Ψ t = t`).
-/

namespace Pool.P0175.Tests

open Pool.P0092 Pool.P0129 Pool.P0092.Tests Pool.P0129.Tests Pool.P0175

/-- Always alive, gap `1`, not played in round 0, played on the `true` coin from round 1 on: clock rate
`0, 1/2, 1/2, …`. -/
def P3 : Probe Bool where
  alive := fun _ _ => true
  g := fun _ _ => 1
  hit := fun s _ z => decide (1 ≤ s) && z

noncomputable def x3 : (s : ℕ) → (Fin s → Bool) → ℝ := fun s _ => if s = 0 then 0 else 1 / 2

theorem rate_P3 : HasRateP fair P3 x3 := by
  intro s ω'
  simp only [P3, x3, Fintype.sum_bool, fair_true, fair_false]
  by_cases hs : s = 0
  · subst hs; simp
  · have : 1 ≤ s := by omega
    simp [hs, this]

theorem mono_x3 : Mono x3 := by
  intro s ω z; simp only [x3]; split_ifs <;> first | contradiction | norm_num | omega

theorem runSum_rag_P3 : ∀ t (ω : Fin t → Bool), runSum (rag P3 x3) t ω = if t = 0 then 0 else ((t : ℝ) - 1) / 2 := by
  intro t
  induction t with
  | zero => intro ω; simp [runSum]
  | succ t ih =>
    intro ω
    have h := ih (Fin.init ω)
    simp only [runSum, rag, ag, P3, x3, if_true] at h ⊢
    rw [h]
    by_cases ht : t = 0
    · subst ht; simp
    · simp [ht]; ring

/-- The identity at a varying rate: expected probing cost `(T-1)/2` for `T ≥ 1`. -/
theorem cost_P3 (T : ℕ) (hT : 1 ≤ T) : Pool.P0129.expect fair T (runSum (pc P3) T) = ((T : ℝ) - 1) / 2 := by
  rw [probe_cost_identityP fair P3 rate_P3]
  rw [show runSum (rag P3 x3) T = fun _ => ((T : ℝ) - 1) / 2 from
    funext fun ω => by rw [runSum_rag_P3]; simp [show T ≠ 0 by omega]]
  exact expect_const T _

/-- Negative control: the constant-rate formula `x·(alive gap)` with the final rate `1/2` is wrong here
(`1/2` at `T = 1`, while the cost is `0`). -/
theorem cost_P3_ne_const : Pool.P0129.expect fair 1 (runSum (pc P3) 1) ≠ 1 / 2 * 1 := by
  rw [cost_P3 1 le_rfl]; norm_num

/-- A probe AHEAD in round 0 (gap `-1`) and behind in round 1 (gap `1`), at rates `0` then `1/2`. -/
def P4 : Probe Bool where
  alive := fun _ _ => true
  g := fun s _ => if s = 0 then -1 else 1
  hit := fun s _ z => decide (1 ≤ s) && z

/-- The credit term is needed: on every path of length 2 the rated gap is `1/2`, while the final rate times the
final alive gap is `0`; `runSum_rag_le` is attained with the credit `1/2`. -/
theorem credit_needed (ω : Fin 2 → Bool) :
    runSum (rag P4 x3) 2 ω = 1 / 2 ∧ xl x3 2 ω * runSum (ag P4) 2 ω = 0 ∧
      runSum (credit P4 x3) 2 ω = 1 / 2 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [runSum, rag, ag, P4, x3]
  · simp [runSum, ag, P4, xl, x3]
  · simp [runSum, credit, ag, P4, xl, x3]

lemma runSum_ag_P3 : ∀ t (ω : Fin t → Bool), runSum (ag P3) t ω = t := by
  intro t
  induction t with
  | zero => intro ω; simp [runSum]
  | succ t ih =>
    intro ω
    have h := ih (Fin.init ω)
    simp only [runSum] at h ⊢
    rw [h]; simp [ag, P3]

/-- Joint satisfiability of `probe_cost_leP` (positive control): on `P3` with the trivial good event and
`Ψ t = t`, all hypotheses hold and the bound applies. -/
theorem probe_cost_leP_P3 (T : ℕ) :
    Pool.P0129.expect fair T (runSum (pc P3) T) ≤
      Pool.P0129.expect fair T (fun ω => xl x3 T ω * (if True then ((T : ℕ) : ℝ) + 1 else (T : ℝ)) +
        runSum (credit P3 x3) T ω) :=
  probe_cost_leP fair P3 rate_P3 mono_x3 T (fun _ _ => True) (fun t _ => (t : ℝ))
    (fun _ _ _ _ => trivial) (fun t _ _ => by push_cast; linarith) (fun _ => by norm_num)
    (fun t ω _ _ => by rw [runSum_ag_P3]) (fun _ _ => by simp [P3])

end Pool.P0175.Tests
