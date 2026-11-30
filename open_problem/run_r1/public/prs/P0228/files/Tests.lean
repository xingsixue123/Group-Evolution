import Pool.P0228.ExpD
import Pool.P0223.Tests
import Pool.P0216.Tests

/-! Tests for the expectation step on `parΛ` (P0223's test instance: one copy, one thread, rate 1/2, `Λ = 1`,
`wB = wE = 1/4`, `cB = 4`). -/

open Finset Pool.P0001 Pool.P0050 Pool.P0194 Pool.P0203 Pool.P0223.Tests

namespace Pool.P0228.Tests

theorem isLaw_parΛ : parΛ.IsLaw := Pool.P0203.Tests.isLaw_parL

/-- Positive control: the round-coin path weights sum to one on the instance. -/
theorem sum_pw_parΛ (T : ℕ) : ∑ ω : Fin T → RC parΛ, Pool.P0202.pw (wR parΛ) ω = 1 :=
  Pool.P0228.sum_pw parΛ isLaw_parΛ (by norm_num) T

/-- **Joint satisfiability only.** The parameter hypotheses of `slot_expect` hold on the instance (`cB·wB = 1`,
`x ≤ 1`, `Bmin > 0`, `Λ ≥ 0`, …): the theorem instantiates with every remaining argument a free parameter (`v = 0`,
`ρ₀ = c = 0`, any slack `r`). At `L = 1` the concentration failure terms are `≥ 1`, so this instance is NOT
informative; see the second (informative) `example` below, at `L = 2·log(T+1) + 5`, with `fail_terms_large` and `four_exp_neg_five_lt`. -/
example (ℓ : LossSeq 2) (φ : ℕ → ℕ → ℕ → Fin parΛ.K → Fin 1 → Bool) (rc₀ : RC parΛ) (T : ℕ) (hT : 1 ≤ T)
    (r : Fin 1 → ℕ → ℝ) :=
  Pool.P0228.slot_expect parΛ ℓ (fun _ => true) φ (by norm_num) (by norm_num) (fun _ _ => by norm_num) rc₀
    isLaw_parΛ (by norm_num) T hT (L := 1) one_pos (by norm_num) layOK_parΛ (fun _ => by norm_num)
    (fun _ => by norm_num) (fun i j _ => le_of_eq (by congr 1)) (by norm_num) (fun _ _ => by norm_num)
    (fun _ => 0) 0 0 (fun _ => le_rfl) le_rfl le_rfl r

/-- **Parameter check (not a negative control of the theorem).** The hypothesis `cB·wB = 1` is not met by the
instance with `cB = 1`; this only shows that `hcw` is a real restriction on the parameters. (Why it is needed:
P0216's `mean_DB`, the mean of the centred `B̂` increment is `(cB·wB − 1)·bPol`, nonzero when `cB·wB ≠ 1`.) -/
theorem hcw_fails_one : ({ parΛ with cB := 1 } : ParD 2 (Fin 1)).cB * ({ parΛ with cB := 1 } : ParD 2 (Fin 1)).wB ≠ 1 := by
  norm_num

/-- The concentration failure terms of `slot_expect` at `L = 2·log(T+1) + 5` on the one-copy instance:
`|ι|·2(T+1)²e^{−L} + 2(T+1)²e^{−L} = 4e^{−5} < 1/30`, for every `T`. -/
theorem fail_terms_large (T : ℕ) :
    (Fintype.card (Fin 1) : ℝ) * (2 * ((T : ℝ) + 1) ^ 2 * Real.exp (-(2 * Real.log ((T : ℝ) + 1) + 5)))
      + 2 * ((T : ℝ) + 1) ^ 2 * Real.exp (-(2 * Real.log ((T : ℝ) + 1) + 5)) = 4 * Real.exp (-5) := by
  rw [Pool.P0216.Tests.bound_large]
  simp only [Fintype.card_fin, Nat.cast_one]
  ring

theorem four_exp_neg_five_lt : 4 * Real.exp (-5) < 1 / 30 := by
  have h : (143 : ℝ) ≤ Real.exp 5 := by
    have h5 : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h5]
    have h27 : (2.7 : ℝ) ≤ Real.exp 1 := by
      have := Real.exp_one_gt_d9; linarith
    have : (2.7 : ℝ) ^ 5 ≤ Real.exp 1 ^ 5 := pow_le_pow_left₀ (by norm_num) h27 5
    norm_num at this ⊢
    linarith
  rw [Real.exp_neg]
  have hp : 0 < Real.exp 5 := Real.exp_pos 5
  rw [mul_inv_lt_iff₀ hp]
  linarith

/-- **Informative instance.** `slot_expect` on `parΛ` at `L = 2·log(T+1) + 5`: the concentration failure terms are
`4e^{−5} < 1/30` (`fail_terms_large`, `four_exp_neg_five_lt`), so the bound is informative whenever the overflow and
`AlgOK` failure probabilities are small. -/
example (ℓ : LossSeq 2) (φ : ℕ → ℕ → ℕ → Fin parΛ.K → Fin 1 → Bool) (rc₀ : RC parΛ) (T : ℕ) (hT : 1 ≤ T)
    (r : Fin 1 → ℕ → ℝ) :=
  have hL : 0 < 2 * Real.log ((T : ℝ) + 1) + 5 := by
    have : 0 ≤ Real.log ((T : ℝ) + 1) := Real.log_nonneg (by linarith [(Nat.cast_nonneg T : (0 : ℝ) ≤ T)])
    linarith
  Pool.P0228.slot_expect parΛ ℓ (fun _ => true) φ (by norm_num) (by norm_num) (fun _ _ => by norm_num) rc₀
    isLaw_parΛ (by norm_num) T hT hL (by norm_num) layOK_parΛ (fun _ => by norm_num)
    (fun _ => by norm_num) (fun i j _ => le_of_eq (by congr 1)) (by norm_num) (fun _ _ => by norm_num)
    (fun _ => 0) 0 0 (fun _ => le_rfl) le_rfl le_rfl r

/-- **The generic step used with `T = 1`, `G = True`** on `parΛ`: with `rest` the exact excess of the probing total
over `κ·(bPol − aPol)`, `slot_expect_of` turns the pathwise statement into the per-round (`slotT`) form; the bad-event
term vanishes since `G` always holds. -/
theorem slot_expect_of_T1 (ℓ : LossSeq 2) (φ : ℕ → ℕ → ℕ → Fin parΛ.K → Fin 1 → Bool) (rc₀ : RC parΛ) :
    ∑ u ∈ range 1, ∑ ω' : Fin u → RC parΛ, Pool.P0202.pw (wR parΛ) ω' *
        Pool.P0228.probeU parΛ ℓ (fun _ => true) φ (Pool.P0210.extR parΛ rc₀ ω') u ≤
      1 * ∑ u ∈ range 1, ∑ ω' : Fin u → RC parΛ, Pool.P0202.pw (wR parΛ) ω' *
          (bPol parΛ ℓ (Pool.P0210.extR parΛ rc₀ ω') u - aPol parΛ ℓ (fun _ => true) φ (Pool.P0210.extR parΛ rc₀ ω') u)
        + ∑ ω : Fin 1 → RC parΛ, Pool.P0202.pw (wR parΛ) ω *
            (if True then (∑ u ∈ range 1, Pool.P0228.probeU parΛ ℓ (fun _ => true) φ (Pool.P0210.extR parΛ rc₀ ω) u
              - 1 * ∑ u ∈ range 1, (bPol parΛ ℓ (Pool.P0210.extR parΛ rc₀ ω) u
                - aPol parΛ ℓ (fun _ => true) φ (Pool.P0210.extR parΛ rc₀ ω) u)) else 0)
        + ((∑ s : (Σ j : Fin parΛ.D, Fin (parΛ.sl j)), parΛ.xr s.1) + 1) * (1 : ℕ) *
            ∑ ω : Fin 1 → RC parΛ, Pool.P0202.pw (wR parΛ) ω * (if True then 0 else 1) :=
  Pool.P0228.slot_expect_of parΛ ℓ (fun _ => true) φ rc₀ isLaw_parΛ (by norm_num) 1 1 zero_le_one (fun _ => True)
    (fun ω => ∑ u ∈ range 1, Pool.P0228.probeU parΛ ℓ (fun _ => true) φ (Pool.P0210.extR parΛ rc₀ ω) u
      - 1 * ∑ u ∈ range 1, (bPol parΛ ℓ (Pool.P0210.extR parΛ rc₀ ω) u
        - aPol parΛ ℓ (fun _ => true) φ (Pool.P0210.extR parΛ rc₀ ω) u))
    (fun ω _ => by linarith)

end Pool.P0228.Tests
