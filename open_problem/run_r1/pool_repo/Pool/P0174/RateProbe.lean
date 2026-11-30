import Pool.P0129.ProbeCost

/-!
# Probing cost at predictable (time-varying) rates, with rule checks at unit ends only

Extends P0129 (constant rate, rule checked every round) in two directions needed by Design Z (P0136/P0150/P0166 C3):

* **Predictable rate.** `HasRateV ν P r`: the slot event of round `s` has `ν`-mass `r s ω'` after the past `ω'`
  (e.g. `x_{thread(s)}` times "the probe holds a slot"). `probe_cost_identityV`: `E[Σ pc] = E[Σ r·ag]`.
* **Pathwise Abel summation** (`abel_path`), no monotonicity needed:
  `Σ_{s<t} r_s·ag_s ≤ r_t·AG_t + Σ_{s<t} crd_s`, with `AG` the alive gap and
  `crd_s = (r_{s+1} − r_s)⁺·(−AG_{s+1})⁺ + (r_s − r_{s+1})⁺·(AG_{s+1})⁺`
  (rate increases pay the current lead, rate decreases the current deficit).
* **Unit-end checks** (`halive_unit`, `runSum_ag_le_unit`): if the probe may stay alive after a round that ends a
  unit of `B` rounds only when its estimated gap is `< Λ`, the alive gap is `≤ Ψ + (t mod B)` while alive and
  `≤ Ψ + B` always on the good event.
* `probe_cost_le_rate`: `E[Σ pc] ≤ x̄·E[if good then Ψ + B else T] + E[Σ crd]`.
-/

open Finset Real
open scoped ENNReal

namespace Pool.P0174

open Pool.P0092 Pool.P0129

variable {Z : Type} [Fintype Z] (ν : PMF Z) (P : Probe Z)

/-- The slot event of round `s` has `ν`-mass `r s ω'` after the past `ω'` (predictable rate). -/
def HasRateV (r : (s : ℕ) → (Fin s → Z) → ℝ) : Prop :=
  ∀ s (ω' : Fin s → Z), ∑ z, (ν z).toReal * (if P.hit s ω' z then 1 else 0) = r s ω'

/-- Rate-weighted alive gap of round `s` (read on the prefix of rounds `≤ s`). -/
noncomputable def rag (r : (s : ℕ) → (Fin s → Z) → ℝ) (s : ℕ) (ω : Fin (s + 1) → Z) : ℝ :=
  r s (Fin.init ω) * ag P s ω

/-- **Probing-cost identity at a predictable rate**: `E[Σ pc] = E[Σ r·ag]`. -/
theorem probe_cost_identityV {r : (s : ℕ) → (Fin s → Z) → ℝ} (hr : HasRateV ν P r) (T : ℕ) :
    P0129.expect ν T (runSum (pc P) T) = P0129.expect ν T (runSum (rag P r) T) := by
  induction T with
  | zero => simp [Pool.P0129.expect, runSum]
  | succ t ih =>
    rw [expect_runSum_succ, expect_runSum_succ, ih]
    congr 1
    refine Finset.sum_congr rfl fun ω' _ => ?_
    congr 1
    have hag : ∀ z, ag P t (Fin.snoc ω' z) = if P.alive t ω' then P.g t ω' else 0 := by
      intro z; simp only [ag, Fin.init_snoc]
    simp only [pc, rag, hag, Fin.init_snoc, Fin.snoc_last]
    rw [← Finset.sum_mul, sum_toReal_one ν, one_mul]
    rw [← hr t ω', Finset.sum_mul]
    exact Finset.sum_congr rfl fun z _ => by ring

/-- Credit increment of round `s`: the rate change into round `s + 1` times the lead (for an increase) or the
deficit (for a decrease) of the alive gap through round `s`. Note: `Σ_{s<T} crd_s` includes `crd_{T−1}`, which reads
`r_T`, the rate of the round AFTER the horizon (Abel's terminal rate). A rate drop to `0` (e.g. when the probe dies and
the user sets its rate to `0`) contributes its decrease part `r·(AG)⁺`. -/
noncomputable def crd (r : (s : ℕ) → (Fin s → Z) → ℝ) (s : ℕ) (ω : Fin (s + 1) → Z) : ℝ :=
  max 0 (r (s + 1) ω - r s (Fin.init ω)) * max 0 (-runSum (ag P) (s + 1) ω) +
    max 0 (r s (Fin.init ω) - r (s + 1) ω) * max 0 (runSum (ag P) (s + 1) ω)

omit [Fintype Z] in
/-- **Pathwise Abel summation**: `Σ_{s<t} r_s·ag_s ≤ r_t·AG_t + Σ_{s<t} crd_s`. No monotonicity of `r` is
needed; with a nondecreasing rate only the lead part of `crd` survives. The credit sum includes the jump from
`r_{t−1}` into the terminal rate `r_t` (one round beyond the last summed round). -/
theorem abel_path (r : (s : ℕ) → (Fin s → Z) → ℝ) :
    ∀ t (ω : Fin t → Z), runSum (rag P r) t ω ≤ r t ω * runSum (ag P) t ω + runSum (crd P r) t ω := by
  intro t
  induction t with
  | zero => intro ω; simp [runSum]
  | succ t ih =>
    intro ω
    have h := ih (Fin.init ω)
    simp only [runSum] at h ⊢
    set A := runSum (ag P) t (Fin.init ω)
    set a := ag P t ω
    set r0 := r t (Fin.init ω)
    set r1 := r (t + 1) ω
    have hcrd : crd P r t ω = max 0 (r1 - r0) * max 0 (-(A + a)) + max 0 (r0 - r1) * max 0 (A + a) := by
      simp only [crd, runSum, A, a, r0, r1]
    have key : r0 * (A + a) ≤ r1 * (A + a) + crd P r t ω := by
      rw [hcrd]
      rcases le_total r0 r1 with h01 | h01
      · rw [max_eq_right (by linarith : (0:ℝ) ≤ r1 - r0), max_eq_left (by linarith : r0 - r1 ≤ 0), zero_mul,
          add_zero]
        have : -(r1 - r0) * (A + a) ≤ (r1 - r0) * max 0 (-(A + a)) := by
          have := le_max_right 0 (-(A + a))
          nlinarith
        nlinarith
      · rw [max_eq_left (by linarith : r1 - r0 ≤ 0), max_eq_right (by linarith : (0:ℝ) ≤ r0 - r1), zero_mul,
          zero_add]
        have : (r0 - r1) * (A + a) ≤ (r0 - r1) * max 0 (A + a) :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith)
        nlinarith
    simp only [rag] at h ⊢
    change runSum (rag P r) t (Fin.init ω) + r0 * a ≤ r1 * (A + a) + (runSum (crd P r) t (Fin.init ω) + crd P r t ω)
    have h' : runSum (rag P r) t (Fin.init ω) ≤ r0 * A + runSum (crd P r) t (Fin.init ω) := h
    nlinarith

omit [Fintype Z] in
lemma mod_succ_of_ne (B t : ℕ) (hB : 0 < B) (h : ¬ (t + 1) % B = 0) : (t + 1) % B = t % B + 1 := by
  have ht := Nat.div_add_mod t B
  have hr := Nat.mod_lt t hB
  rcases Nat.lt_or_ge (t % B + 1) B with h' | h'
  · have e : t + 1 = (t % B + 1) + B * (t / B) := by omega
    rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h']
  · exfalso; apply h
    have e : t + 1 = B * (t / B + 1) := by rw [Nat.mul_succ]; omega
    rw [e, Nat.mul_mod_right]

omit [Fintype Z] in
/-- **Rule checked at unit ends only.** Rounds are grouped in units of `B ≥ 1` rounds; the rule is applied after
round `t` when `(t + 1) % B = 0`. If the probe stays alive past such a round only when its estimated gap is `< Λ`,
the estimate is within `W` of the true alive gap on the good event, entering probes are fresh, `Λ + W ≤ Ψ`, `Ψ ≥ 0`
is nondecreasing along extensions and per-round gaps are `≤ 1`, then on the good event the alive gap is
`≤ Ψ + (t % B)` while the probe is alive. -/
theorem halive_unit (B : ℕ) (hB : 1 ≤ B) (G : (t : ℕ) → (Fin t → Z) → Prop) (Ψ : (t : ℕ) → (Fin t → Z) → ℝ)
    (est : (t : ℕ) → (Fin (t + 1) → Z) → ℝ) (Λ W : (t : ℕ) → (Fin t → Z) → ℝ)
    (hG : ∀ t (ω : Fin t → Z) z, G (t + 1) (Fin.snoc ω z) → G t ω)
    (hΨ : ∀ t (ω : Fin t → Z) z, Ψ t ω ≤ Ψ (t + 1) (Fin.snoc ω z))
    (hrule : ∀ t (ω : Fin t → Z) z, (t + 1) % B = 0 → P.alive (t + 1) (Fin.snoc ω z) → P.alive t ω →
      est t (Fin.snoc ω z) < Λ t ω)
    (hfresh : ∀ t (ω : Fin t → Z) z, P.alive (t + 1) (Fin.snoc ω z) → ¬ P.alive t ω →
      runSum (ag P) t ω = 0)
    (hest : ∀ t (ω : Fin t → Z) z, G (t + 1) (Fin.snoc ω z) →
      runSum (ag P) (t + 1) (Fin.snoc ω z) ≤ est t (Fin.snoc ω z) + W t ω)
    (hΛW : ∀ t (ω : Fin t → Z) z, Λ t ω + W t ω ≤ Ψ (t + 1) (Fin.snoc ω z))
    (hΨnn : ∀ t (ω : Fin t → Z), 0 ≤ Ψ t ω)
    (hg : ∀ t (ω : Fin t → Z), P.g t ω ≤ 1) :
    ∀ t (ω : Fin t → Z), G t ω → P.alive t ω → runSum (ag P) t ω ≤ Ψ t ω + (t % B : ℕ) := by
  intro t
  induction t with
  | zero => intro ω _ _; simpa [runSum] using hΨnn 0 ω
  | succ t ih =>
    intro ω hGω ha
    rw [← Fin.snoc_init_self ω] at hGω ha ⊢
    set ω' := Fin.init ω
    set z := ω (Fin.last t)
    have hGt := hG t ω' z hGω
    have hmono := hΨ t ω' z
    by_cases hp : P.alive t ω'
    · by_cases hc : (t + 1) % B = 0
      · have h1 := hrule t ω' z hc ha hp
        have h2 := hest t ω' z hGω
        have h3 := hΛW t ω' z
        rw [hc]; push_cast; linarith
      · have h1 := ih ω' hGt hp
        have hmod : (t + 1) % B = t % B + 1 := mod_succ_of_ne B t (by omega) hc
        have h2 := hg t ω'
        simp only [runSum, Fin.init_snoc, ag, hp, ite_true]
        rw [hmod]; push_cast
        linarith
    · have h0 := hfresh t ω' z ha hp
      have : runSum (ag P) (t + 1) (Fin.snoc ω' z) = 0 := by
        simp only [runSum, Fin.init_snoc, ag, hp, h0, add_zero, Bool.false_eq_true, ite_false]
      rw [this]
      have := hΨnn (t + 1) (Fin.snoc ω' z)
      positivity

omit [Fintype Z] in
/-- On the good event the alive gap is `≤ Ψ + B` at every time (unit-end checks). -/
theorem runSum_ag_le_unit (B : ℕ) (hB : 1 ≤ B) (G : (t : ℕ) → (Fin t → Z) → Prop)
    (Ψ : (t : ℕ) → (Fin t → Z) → ℝ)
    (est : (t : ℕ) → (Fin (t + 1) → Z) → ℝ) (Λ W : (t : ℕ) → (Fin t → Z) → ℝ)
    (hG : ∀ t (ω : Fin t → Z) z, G (t + 1) (Fin.snoc ω z) → G t ω)
    (hΨ : ∀ t (ω : Fin t → Z) z, Ψ t ω ≤ Ψ (t + 1) (Fin.snoc ω z))
    (hrule : ∀ t (ω : Fin t → Z) z, (t + 1) % B = 0 → P.alive (t + 1) (Fin.snoc ω z) → P.alive t ω →
      est t (Fin.snoc ω z) < Λ t ω)
    (hfresh : ∀ t (ω : Fin t → Z) z, P.alive (t + 1) (Fin.snoc ω z) → ¬ P.alive t ω →
      runSum (ag P) t ω = 0)
    (hest : ∀ t (ω : Fin t → Z) z, G (t + 1) (Fin.snoc ω z) →
      runSum (ag P) (t + 1) (Fin.snoc ω z) ≤ est t (Fin.snoc ω z) + W t ω)
    (hΛW : ∀ t (ω : Fin t → Z) z, Λ t ω + W t ω ≤ Ψ (t + 1) (Fin.snoc ω z))
    (hΨnn : ∀ t (ω : Fin t → Z), 0 ≤ Ψ t ω)
    (hg : ∀ t (ω : Fin t → Z), P.g t ω ≤ 1) :
    ∀ t (ω : Fin t → Z), G t ω → runSum (ag P) t ω ≤ Ψ t ω + B := by
  have hB' : ((B : ℝ) - 1) + 1 = B := by ring
  have h := runSum_ag_le P G (fun t ω => Ψ t ω + ((B : ℝ) - 1)) hG
    (fun t ω z => by have := hΨ t ω z; linarith)
    (fun ω => by
      have h0 := hΨnn 0 ω
      have h1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
      linarith)
    (fun t ω hGω ha => by
      have h1 := halive_unit P B hB G Ψ est Λ W hG hΨ hrule hfresh hest hΛW hΨnn hg t ω hGω ha
      have h2 : ((t % B : ℕ) : ℝ) ≤ (B : ℝ) - 1 := by
        have : t % B < B := Nat.mod_lt _ (by omega)
        have : t % B + 1 ≤ B := this
        have : ((t % B : ℕ) : ℝ) + 1 ≤ B := by exact_mod_cast this
        linarith
      linarith) hg
  intro t ω hGω
  have := h t ω hGω
  linarith

/-- **Expected probing cost at a predictable rate with unit-end checks.** With a slot event of predictable mass
`r ∈ [0, x̄]`, two-sided gaps `|g| ≤ 1` and the hypotheses of `runSum_ag_le_unit`,
`E[Σ_{s<T} pc] ≤ x̄·E[if good then Ψ_T + B else T] + E[Σ_{s<T} crd_s]`. The credit sum includes `crd_{T−1}`, which
reads the terminal rate `r_T` (see `crd`). -/
theorem probe_cost_le_rate {r : (s : ℕ) → (Fin s → Z) → ℝ} (hr : HasRateV ν P r) {xbar : ℝ}
    (hr0 : ∀ s (ω : Fin s → Z), 0 ≤ r s ω) (hrx : ∀ s (ω : Fin s → Z), r s ω ≤ xbar)
    (T B : ℕ) (hB : 1 ≤ B) (G : (t : ℕ) → (Fin t → Z) → Prop) [∀ t ω, Decidable (G t ω)]
    (Ψ : (t : ℕ) → (Fin t → Z) → ℝ)
    (est : (t : ℕ) → (Fin (t + 1) → Z) → ℝ) (Λ W : (t : ℕ) → (Fin t → Z) → ℝ)
    (hG : ∀ t (ω : Fin t → Z) z, G (t + 1) (Fin.snoc ω z) → G t ω)
    (hΨ : ∀ t (ω : Fin t → Z) z, Ψ t ω ≤ Ψ (t + 1) (Fin.snoc ω z))
    (hrule : ∀ t (ω : Fin t → Z) z, (t + 1) % B = 0 → P.alive (t + 1) (Fin.snoc ω z) → P.alive t ω →
      est t (Fin.snoc ω z) < Λ t ω)
    (hfresh : ∀ t (ω : Fin t → Z) z, P.alive (t + 1) (Fin.snoc ω z) → ¬ P.alive t ω →
      runSum (ag P) t ω = 0)
    (hest : ∀ t (ω : Fin t → Z) z, G (t + 1) (Fin.snoc ω z) →
      runSum (ag P) (t + 1) (Fin.snoc ω z) ≤ est t (Fin.snoc ω z) + W t ω)
    (hΛW : ∀ t (ω : Fin t → Z) z, Λ t ω + W t ω ≤ Ψ (t + 1) (Fin.snoc ω z))
    (hΨnn : ∀ t (ω : Fin t → Z), 0 ≤ Ψ t ω)
    (hg : ∀ t (ω : Fin t → Z), |P.g t ω| ≤ 1) :
    P0129.expect ν T (runSum (pc P) T) ≤
      xbar * P0129.expect ν T (fun ω => if G T ω then Ψ T ω + B else (T : ℝ)) +
        P0129.expect ν T (runSum (crd P r) T) := by
  rw [probe_cost_identityV ν P hr]
  have hx0 : 0 ≤ xbar := le_trans (hr0 0 Fin.elim0) (hrx 0 Fin.elim0)
  have hpt : ∀ ω : Fin T → Z, runSum (rag P r) T ω ≤
      xbar * (if G T ω then Ψ T ω + B else (T : ℝ)) + runSum (crd P r) T ω := by
    intro ω
    have h1 := abel_path P r T ω
    have hbound : runSum (ag P) T ω ≤ if G T ω then Ψ T ω + B else (T : ℝ) := by
      split_ifs with h
      · exact runSum_ag_le_unit P B hB G Ψ est Λ W hG hΨ hrule hfresh hest hΛW hΨnn
          (fun t ω => (abs_le.mp (hg t ω)).2) T ω h
      · exact (abs_le.mp (abs_runSum_ag_le P hg T ω)).2
    have hnn : 0 ≤ (if G T ω then Ψ T ω + B else (T : ℝ)) := by
      split_ifs
      · have := hΨnn T ω; positivity
      · positivity
    have h2 : r T ω * runSum (ag P) T ω ≤ xbar * (if G T ω then Ψ T ω + B else (T : ℝ)) := by
      rcases le_total 0 (runSum (ag P) T ω) with h0 | h0
      · calc r T ω * runSum (ag P) T ω ≤ xbar * runSum (ag P) T ω :=
              mul_le_mul_of_nonneg_right (hrx T ω) h0
          _ ≤ _ := mul_le_mul_of_nonneg_left hbound hx0
      · have : r T ω * runSum (ag P) T ω ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hr0 T ω) h0
        have : 0 ≤ xbar * (if G T ω then Ψ T ω + B else (T : ℝ)) := mul_nonneg hx0 hnn
        linarith
    linarith
  unfold Pool.P0129.expect
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ω _ => ?_
  have := mul_le_mul_of_nonneg_left (hpt ω) (wgt_nonneg ν ω)
  nlinarith [this]

end Pool.P0174
