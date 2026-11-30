import Pool

/-!
# Audit (claims): the explicit constants/exponents that PR texts and EXIT files attribute to the results.

`Pool.P0161.mainAt`, `Pool.P0173.mainCoin` and `Pool.P0294.main` only state `MinimaxPolylogAchievable`
(existential `C k C' k'`). Here the witness of P0173's recursion (`minimax_of_StepAtIn`, copied verbatim with the
witness exposed) is stated, and instantiated
* at P0161's `DZStepAt c k` (P0161's CLAIM text: regret `12·max(c,1)²·4^k·√(nT)·log(nT)^{2k}`), and
* at P0294's chain (`goodBound` → P0292 `famHyp` → P0278 `stepAtIn`), which gives memory exponent 31 and regret
  log-exponent 60 for the family the pool's proof constructs.
This does not say that 31/60 are the best exponents of the construction; it says which exponents the merged proof
witnesses.
-/

open Pool.P0001 Pool.P0161 Pool.P0173

namespace Audit.Exponents

/-- P0173's `minimax_of_StepAtIn`, with the witness constants exposed (proof copied from P0173/StepClass.lean). -/
theorem explicit_of_StepAtIn {Cls : ∀ {n : ℕ}, Machine n → Prop} {c : ℝ} {k : ℕ}
    (hstep : StepAtIn Cls c k)
    (hzero : ∀ (n : ℕ), 1 ≤ n → ∃ M0 : Machine n, Cls M0 ∧ M0.IsHomogeneous ∧ M0.memBits ≤ 0) :
    ∃ F : Family, (∀ n T hn, (F n T hn).IsHomogeneous) ∧
      MemoryBound F (2 * max c 1 * 2 ^ k) (k + 1) ∧
      RegretBound F (fun n T =>
        12 * max c 1 ^ 2 * 4 ^ k * Real.sqrt (n * T) * Real.log (n * T) ^ (2 * k)) := by
  classical
  let F : Family := fun n T hn =>
    if h : n ≤ T ∧ 2 ≤ n then Classical.choose (exists_machineIn hstep hzero hn T (le_trans hn h.1))
    else triv n hn
  have hspec : ∀ n T (hn : 1 ≤ n) (h : n ≤ T ∧ 2 ≤ n), F n T hn =
      Classical.choose (exists_machineIn hstep hzero hn T (le_trans hn h.1)) := by
    intro n T hn h; simp only [F, dif_pos h]
  have htriv : ∀ n T (hn : 1 ≤ n) (h : ¬ (n ≤ T ∧ 2 ≤ n)), F n T hn = triv n hn := by
    intro n T hn h; simp only [F, dif_neg h]
  set c₁ := max c 1 with hc₁
  have hc₁1 : 1 ≤ c₁ := le_max_right _ _
  have hLam : ∀ n T, 2 ≤ n → n ≤ T →
      Lam c k n T ≤ c₁ * 2 ^ k * Real.log ((n : ℝ) * T) ^ k := by
    intro n T h2 hnT
    have hl := one_le_log h2 hnT
    unfold Lam Lg
    rw [mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) k)
      (by linarith)
  refine ⟨F, ?_, ?_, ?_⟩
  · intro n T hn
    by_cases h : n ≤ T ∧ 2 ≤ n
    · rw [hspec n T hn h]
      exact (Classical.choose_spec (exists_machineIn hstep hzero hn T (le_trans hn h.1))).2.1
    · rw [htriv n T hn h]; exact triv_isHomogeneous n hn
  · intro n T hn hnT
    have hl0 : 0 ≤ Real.log ((n : ℝ) * T) := Lg_nonneg hn (le_trans hn hnT)
    by_cases h : n ≤ T ∧ 2 ≤ n
    · rw [hspec n T hn h]
      have hm := (Classical.choose_spec (exists_machineIn hstep hzero hn T (le_trans hn h.1))).2.2.1
      have hΛ0 : 0 ≤ Lam c k n T := le_trans zero_le_one (one_le_Lam hn (le_trans hn hnT))
      calc _ ≤ (Nat.log 2 T : ℝ) * Lam c k n T := hm
        _ ≤ (2 * Real.log ((n : ℝ) * T)) * (c₁ * 2 ^ k * Real.log ((n : ℝ) * T) ^ k) :=
            mul_le_mul (natLog_le_two_log hn hnT) (hLam n T h.2 hnT) hΛ0 (by positivity)
        _ = 2 * c₁ * 2 ^ k * Real.log ((n : ℝ) * T) ^ (k + 1) := by ring
    · rw [htriv n T hn h, triv_memBits]; positivity
  · intro n T hn hnT ℓ
    have hl0 : 0 ≤ Real.log ((n : ℝ) * T) := Lg_nonneg hn (le_trans hn hnT)
    by_cases h : n ≤ T ∧ 2 ≤ n
    · rw [hspec n T hn h]
      have hr := (Classical.choose_spec (exists_machineIn hstep hzero hn T (le_trans hn h.1))).2.2.2 ℓ
      have hΛ1 := one_le_Lam (c := c) (k := k) hn (le_trans hn hnT)
      have hΛ2 : Lam c k n T ^ 2 ≤ c₁ ^ 2 * 4 ^ k * Real.log ((n : ℝ) * T) ^ (2 * k) := by
        calc Lam c k n T ^ 2 ≤ (c₁ * 2 ^ k * Real.log ((n : ℝ) * T) ^ k) ^ 2 :=
              pow_le_pow_left₀ (by linarith) (hLam n T h.2 hnT) 2
          _ = c₁ ^ 2 * 4 ^ k * Real.log ((n : ℝ) * T) ^ (2 * k) := by
              rw [show (4 : ℝ) ^ k = (2 ^ k) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num,
                pow_mul]; ring
      calc _ ≤ 12 * Lam c k n T ^ 2 * Real.sqrt (n * T) := hr
        _ ≤ 12 * (c₁ ^ 2 * 4 ^ k * Real.log ((n : ℝ) * T) ^ (2 * k)) * Real.sqrt (n * T) := by
            gcongr
        _ = 12 * c₁ ^ 2 * 4 ^ k * Real.sqrt (n * T) * Real.log ((n : ℝ) * T) ^ (2 * k) := by ring
    · have hn1 : n = 1 := by omega
      subst hn1
      rw [Pool.P0161.regret_one]; positivity

/-- P0161's CLAIM text (`12·max(c,1)²·4^k·√(nT)·log(nT)^{2k}`, memory `2·max(c,1)·2^k·log^{k+1}`) holds as a
consequence of `DZStepAt c k` (it is the proof's witness; P0161's merged statement does not carry it). -/
theorem p0161_claim_text {c : ℝ} {k : ℕ} (h : DZStepAt c k) :
    ∃ F : Family, (∀ n T hn, (F n T hn).IsHomogeneous) ∧
      MemoryBound F (2 * max c 1 * 2 ^ k) (k + 1) ∧
      RegretBound F (fun n T =>
        12 * max c 1 ^ 2 * 4 ^ k * Real.sqrt (n * T) * Real.log (n * T) ^ (2 * k)) :=
  explicit_of_StepAtIn (Cls := fun _ => True) (stepAtIn_true.mpr h)
    (fun n hn => ⟨triv n hn, trivial, triv_isHomogeneous n hn, by rw [triv_memBits]⟩)

/-- The per-level constant of P0294's chain. -/
noncomputable def cFinal : ℝ := max (Pool.P0292.CF (100000000000000000 * 5 ^ 30)) 0 + 6

/-- The step that P0294's chain proves: P0173's `StepAtIn CoinCls` at `c = cFinal`, `k = max 28 30 = 30`. -/
theorem stepFinal : StepAtIn (fun {n} M => CoinCls (n := n) M) cFinal (max 28 30) :=
  Pool.P0278.stepAtIn (Pool.P0292.famHyp Pool.P0294.goodBound)

/-- The exponents witnessed by the merged proof of the main result: memory `log(nT)^31`, regret
`√(nT)·log(nT)^60`, with constants `2·cFinal·2^30` and `12·cFinal²·4^30` (`cFinal ≈ 9.3·10^37`). -/
theorem p0294_explicit :
    ∃ F : Family, (∀ n T hn, (F n T hn).IsHomogeneous) ∧
      MemoryBound F (2 * max cFinal 1 * 2 ^ 30) 31 ∧
      RegretBound F (fun n T =>
        12 * max cFinal 1 ^ 2 * 4 ^ 30 * Real.sqrt (n * T) * Real.log (n * T) ^ 60) :=
  explicit_of_StepAtIn stepFinal coinCls_zero

/-- Sanity: `max 28 30 = 30`, so the exponents above are `k + 1 = 31` and `2k = 60` for P0294's `k`. -/
example : max 28 30 = 30 := rfl

end Audit.Exponents

#print axioms Audit.Exponents.p0161_claim_text
#print axioms Audit.Exponents.p0294_explicit
