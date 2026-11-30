import Pool.P0129.ProbeCost

/-!
# Probing cost at a predictable, nondecreasing rate (P0166's C3, stochastic part)

P0129 proves P0014's probing-cost identity `E[Σ pc] = x·E[Σ ag]` for a CONSTANT rate `x`. In P0150/P0166's design a
member's probe rate follows its current thread, so it is a clock-determined, nondecreasing function of the round
(P0171 bounds its variance proxy). Here:

* `Pool.P0175.HasRateP ν P x`: the slot event has `ν`-mass `x s ω'` after every past `ω'` (a predictable rate;
  clock-determined rates are the case `x s ω' = x s`; `Pool.P0175.HasRate.toP` embeds P0129's constant rate).
* **`Pool.P0175.probe_cost_identityP`**: `E[Σ pc] = E[Σ_s x_s·ag_s]`.
* **`Pool.P0175.runSum_rag_le`** (pathwise Abel, P0154's `abel_le` in the coin-path form): for a rate that is
  nondecreasing along every extension (`Pool.P0175.Mono`),
  `Σ_s x_s·ag_s ≤ x_last·G_T + Σ_s (x_s − x_{s−1})·(−G_s)⁺` (`Pool.P0175.xl`, `Pool.P0175.credit`), `G_t` the alive gap
  of the first `t` rounds.
* **`Pool.P0175.probe_cost_leP`**: on P0129's prefix-closed good event (alive gap `≤ Ψ` while alive, `|g| ≤ 1`),
  `E[Σ pc] ≤ E[x_last·(if good then Ψ+1 else T) + Σ_s credit_s]`.

The credit term is what P0154/P0162's deterministic credit lemmas bound (leads at rate jumps against ALG's interval
guarantees); that composition and the good event's probability are NOT done here. A rate that stops changing when the
probe dies (the analysis may define the dead probe's slot event freely, since its cost is `0`) makes `x_last` the rate
at death.
-/

open Finset Real

namespace Pool.P0175

open Pool.P0092 Pool.P0129

variable {Z : Type} [Fintype Z] (ν : PMF Z) (P : Probe Z)

/-- The probe's slot event has `ν`-mass `x s ω'` after the past `ω'` (a predictable rate). -/
def HasRateP (x : (s : ℕ) → (Fin s → Z) → ℝ) : Prop :=
  ∀ s (ω' : Fin s → Z), ∑ z, (ν z).toReal * (if P.hit s ω' z then 1 else 0) = x s ω'

theorem HasRateP.nonneg {x : (s : ℕ) → (Fin s → Z) → ℝ} (hx : HasRateP ν P x) (s : ℕ) (ω' : Fin s → Z) :
    0 ≤ x s ω' := by
  rw [← hx s ω']
  exact Finset.sum_nonneg fun z _ => mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num)

/-- A constant rate is a predictable rate. -/
theorem HasRate.toP {x : ℝ} (hx : HasRate ν P x) : HasRateP ν P (fun _ _ => x) := hx

/-- Rated alive gap: `x_s · (gap on alive rounds)`. -/
noncomputable def rag (x : (s : ℕ) → (Fin s → Z) → ℝ) (s : ℕ) (ω : Fin (s + 1) → Z) : ℝ :=
  x s (Fin.init ω) * ag P s ω

/-- **Probing-cost identity at a predictable rate**: `E[Σ pc] = E[Σ_s x_s · ag_s]`. -/
theorem probe_cost_identityP {x : (s : ℕ) → (Fin s → Z) → ℝ} (hx : HasRateP ν P x) (T : ℕ) :
    Pool.P0129.expect ν T (runSum (pc P) T) = Pool.P0129.expect ν T (runSum (rag P x) T) := by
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
    rw [← hx t ω', Finset.sum_mul]
    exact Finset.sum_congr rfl fun z _ => by ring

/-- The rate in force at the last round of a past of length `t` (`x 0` for the empty past). -/
noncomputable def xl (x : (s : ℕ) → (Fin s → Z) → ℝ) : (t : ℕ) → (Fin t → Z) → ℝ
  | 0, ω => x 0 ω
  | t + 1, ω => x t (Fin.init ω)

/-- Credit increment at round `s`: the rate jump times the current lead `(-G_s)⁺`. -/
noncomputable def credit (x : (s : ℕ) → (Fin s → Z) → ℝ) (s : ℕ) (ω : Fin (s + 1) → Z) : ℝ :=
  (x s (Fin.init ω) - xl x s (Fin.init ω)) * max 0 (-runSum (ag P) s (Fin.init ω))

/-- Nondecreasing along every extension of the past. -/
def Mono (x : (s : ℕ) → (Fin s → Z) → ℝ) : Prop :=
  ∀ s (ω : Fin s → Z) z, x s ω ≤ x (s + 1) (Fin.snoc ω z)

omit [Fintype Z] in
lemma xl_le {x : (s : ℕ) → (Fin s → Z) → ℝ} (hm : Mono x) : ∀ t (ω : Fin t → Z), xl x t ω ≤ x t ω
  | 0, ω => le_rfl
  | t + 1, ω => by
    simp only [xl]
    have := hm t (Fin.init ω) (ω (Fin.last t))
    rwa [Fin.snoc_init_self] at this

omit [Fintype Z] in
/-- **Abel along the path.** With a nondecreasing predictable rate,
`Σ_s x_s·ag_s ≤ x_last·G_T + Σ_s (x_s − x_{s-1})·(−G_s)⁺`, `G_t` the alive gap of the first `t` rounds. -/
theorem runSum_rag_le {x : (s : ℕ) → (Fin s → Z) → ℝ} (hm : Mono x) :
    ∀ T (ω : Fin T → Z), runSum (rag P x) T ω ≤ xl x T ω * runSum (ag P) T ω + runSum (credit P x) T ω := by
  intro T
  induction T with
  | zero => intro ω; simp [runSum]
  | succ t ih =>
    intro ω
    have h := ih (Fin.init ω)
    have hle := xl_le hm t (Fin.init ω)
    set G := runSum (ag P) t (Fin.init ω)
    set a := ag P t ω
    set xt := x t (Fin.init ω)
    set xp := xl x t (Fin.init ω)
    have e1 : runSum (rag P x) (t + 1) ω = runSum (rag P x) t (Fin.init ω) + xt * a := rfl
    have e2 : runSum (ag P) (t + 1) ω = G + a := rfl
    have e3 : runSum (credit P x) (t + 1) ω =
        runSum (credit P x) t (Fin.init ω) + (xt - xp) * max 0 (-G) := rfl
    have e4 : xl x (t + 1) ω = xt := rfl
    rw [e1, e2, e3, e4]
    have hk : xp * G ≤ xt * G + (xt - xp) * max 0 (-G) := by
      have h1 : 0 ≤ xt - xp := by linarith
      have h2 : -G ≤ max 0 (-G) := le_max_right _ _
      nlinarith
    nlinarith

/-- **Expected probing cost at a nondecreasing predictable rate.** On a prefix-closed good event the alive gap is
`≤ Ψ + 1` (as in P0129); off it, `≤ T`. Then
`E[Σ pc] ≤ E[x_last·(if good then Ψ+1 else T) + Σ_s (x_s − x_{s-1})·(−G_s)⁺]`.
Here `x_last = xl x T ω` is the rate at the LAST round `T − 1` of the path, not at the probe's death; the two
agree only for rates that are frozen once the probe is dead (which the analysis may impose, since a dead
probe's slot event costs nothing). -/
theorem probe_cost_leP {x : (s : ℕ) → (Fin s → Z) → ℝ} (hx : HasRateP ν P x) (hm : Mono x) (T : ℕ)
    (Gd : (t : ℕ) → (Fin t → Z) → Prop) [∀ t ω, Decidable (Gd t ω)]
    (Ψ : (t : ℕ) → (Fin t → Z) → ℝ)
    (hG : ∀ t (ω : Fin t → Z) z, Gd (t + 1) (Fin.snoc ω z) → Gd t ω)
    (hΨ : ∀ t (ω : Fin t → Z) z, Ψ t ω ≤ Ψ (t + 1) (Fin.snoc ω z))
    (hΨ0 : ∀ ω : Fin 0 → Z, 0 ≤ Ψ 0 ω + 1)
    (halive : ∀ t (ω : Fin t → Z), Gd t ω → P.alive t ω → runSum (ag P) t ω ≤ Ψ t ω)
    (hg : ∀ t (ω : Fin t → Z), |P.g t ω| ≤ 1) :
    Pool.P0129.expect ν T (runSum (pc P) T) ≤
      Pool.P0129.expect ν T (fun ω => xl x T ω * (if Gd T ω then Ψ T ω + 1 else (T : ℝ)) + runSum (credit P x) T ω) := by
  rw [probe_cost_identityP ν P hx]
  unfold Pool.P0129.expect
  refine Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (wgt_nonneg ν ω)
  refine (runSum_rag_le P hm T ω).trans (add_le_add ?_ le_rfl)
  have hxl : 0 ≤ xl x T ω := by
    cases T with
    | zero => exact hx.nonneg ν P 0 ω
    | succ t => exact hx.nonneg ν P t _
  refine mul_le_mul_of_nonneg_left ?_ hxl
  split_ifs with h
  · exact runSum_ag_le P Gd Ψ hG hΨ hΨ0 halive (fun t ω => (abs_le.mp (hg t ω)).2) T ω h
  · exact (abs_le.mp (abs_runSum_ag_le P hg T ω)).2

end Pool.P0175
