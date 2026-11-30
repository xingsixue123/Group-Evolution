import Pool.P0287.Overflow
import Pool.P0283.FitAll
import Pool.P0290.Instance

/-!
# The bad term at P0284's machine (P0262's F7, bad-event piece)

* `TF`: P0283's `TW` for `famM` (`famM_P_eq : (famM n T q A).P = TF n T q A`, by `rfl`).
* `tails_le`: at P0284's confidence `Lx`, the exponential tails of P0283's bound total `≤ 1/(Tp+1)`.
* **`badTerm_famM`**: P0283's `badTermP_twin_avg1` at `famM` (hypotheses from P0261/P0284, `B` from P0287's
  `notFitAll_famM`, `κ = ηA`, `Lp = Lc = Lx`): the array-averaged bad term is `≤ 2/(Tp+1)² + 1/(Tp+1)`.
-/

namespace Pool.P0293

attribute [local instance] Pool.P0082.coinFintype

open Finset Pool.P0001 Pool.P0050 Pool.P0194 Pool.P0201 Pool.P0261 Pool.P0284 Pool.P0287
open scoped Pool.P0290

variable (n T : ℕ) [NeZero n] (q : ℝ) (A : Pool.P0050.CoinAlg n)

theorem Tp_le_LA : Tp T ≤ 2 ^ LA T := by
  unfold Tp LA; exact Nat.pow_le_pow_right (by norm_num) (by omega)

theorem ηA_le_one : ηA n T q ≤ 1 := by
  unfold ηA; rw [div_le_one (lt_max_of_lt_left one_pos)]; exact le_max_left _ _

theorem εA_pos : 0 < εA n T q := by
  unfold εA; have := ηA_pos n T q; have : (0 : ℝ) < Tp T := by exact_mod_cast Tp_pos T
  positivity

/-- The exponential tails at the confidence level `Lx`: `(3|ι|+4)·(Tp+1)²·e^{−Lx} ≤ 1/(Tp+1)`. -/
theorem tails_le :
    (Fintype.card (CpG n (Tp T)) * (2 * ((Tp T : ℝ) + 1) ^ 2 * Real.exp (-Lx n T)) +
        2 * ((Tp T : ℝ) + 1) ^ 2 * Real.exp (-Lx n T)) +
      ((Fintype.card (CpG n (Tp T)) : ℝ) + 2) * (((Tp T : ℝ) + 1) ^ 2 * Real.exp (-Lx n T)) ≤
      1 / ((Tp T : ℝ) + 1) := by
  have h := Pool.P0276.exp_term_le (T := Tp T) (c := 4 * Fintype.card (CpG n (Tp T)) + 4) (L := Lx n T)
    (by positivity) (by unfold Lx; exact le_rfl)
  have hx : 0 ≤ ((Tp T : ℝ) + 1) ^ 2 * Real.exp (-Lx n T) := by positivity
  have hc : (0 : ℝ) ≤ Fintype.card (CpG n (Tp T)) := Nat.cast_nonneg _
  nlinarith

/-- P0283's `TW` for `famM`: P0236's finite twin on P0284's margins (`(famM n T q A).P` is this, by `rfl`). -/
noncomputable abbrev TF : ParD n (CpG n (Tp T)) :=
  Pool.P0236.withTwin (P1 n T q A) (ηA n T q) (εA n T q) (LA T) (NA n T q) (NA n T q) (ηA n T q) (wEA n T q A)
    (Dn (Tp T) * Sl n (Tp T) + 1) (Tp T)

theorem famM_P_eq : (famM n T q A).P = TF n T q A := rfl

open Classical in
set_option maxHeartbeats 2000000 in
/-- **The bad term of P0246's machine bound, averaged over the arrays, at P0284's machine**: with the self-rounding
ALG's budgets (P0243's `vOK`, `ρOK`, `rOK`, `δ = ε`, `c = 0`), `κ = ηA` and the confidence `Lp = Lc = Lx`, the average
is `≤ 2/(Tp+1)² + 1/(Tp+1)`. -/
theorem badTerm_famM (hn : 1 ≤ n) (hq : 0 < q) (hq1 : q ≤ 1 / 32) (ℓ : LossSeq n) (rc₀ : RC (TF n T q A)) :
    ∑ ω2, Pool.P0048.wtv (Pool.P0091.pC (NE := Tp T) (D := (QF n T q A).D) (Lt := Ld (Tp T))
        (K := (QF n T q A).K) (1 / (n : ℝ)) (qf n (Tp T))) ω2 *
      Pool.P0246.badTermP (TF n T q A) ℓ
        (Pool.P0082.ωsC (QF n T q A).E (Tp T) (QF n T q A).D (Ld (Tp T)) (QF n T q A).K ω2)
        (Pool.P0082.φC (Tp T) (QF n T q A).D (Ld (Tp T)) (QF n T q A).K ω2) rc₀ (Tp T) (Lx n T)
        (Pool.P0243.vOK (P1 n T q A) (ηA n T q) (LA T) (NA n T q) (NA n T q) (ηA n T q) (wEA n T q A)
          (Pool.P0225.ρStar (ηA n T q) (LA T) (NA n T q) (NA n T q) (ηA n T q) (wEA n T q A) (εA n T q)) ℓ
          (Pool.P0082.ωsC (QF n T q A).E (Tp T) (QF n T q A).D (Ld (Tp T)) (QF n T q A).K ω2)
          (Pool.P0082.φC (Tp T) (QF n T q A).D (Ld (Tp T)) (QF n T q A).K ω2) rc₀ (Tp T) (ηA n T q))
        (Pool.P0243.ρOK (ηA n T q) (LA T) (ηA n T q) (wEA n T q A) (ι := CpG n (Tp T)) (Tp T) (εA n T q)
          (ηA n T q) (Lx n T)) 0
        (Pool.P0243.rOK (P1 n T q A) (ηA n T q) (LA T) (NA n T q) (NA n T q) (ηA n T q) (wEA n T q A)
          (Pool.P0225.ρStar (ηA n T q) (LA T) (NA n T q) (NA n T q) (ηA n T q) (wEA n T q A) (εA n T q)) ℓ
          (Pool.P0082.ωsC (QF n T q A).E (Tp T) (QF n T q A).D (Ld (Tp T)) (QF n T q A).K ω2)
          (Pool.P0082.φC (Tp T) (QF n T q A).D (Ld (Tp T)) (QF n T q A).K ω2) rc₀ (Tp T) (εA n T q) (ηA n T q)
          (Lx n T)) ≤
      2 / ((Tp T : ℝ) + 1) ^ 2 + 1 / ((Tp T : ℝ) + 1) := by
  have hB := notFitAll_famM n T q A hn hq hq1 ℓ rc₀
  have hw := wEA_ge n T q A hq hq1
  have h := Pool.P0283.badTermP_twin_avg1 (P1 n T q A) (ηA n T q) (εA n T q) (LA T) (NA n T q) (NA n T q)
    (ηA n T q) (wEA n T q A) (Dn (Tp T) * Sl n (Tp T) + 1) (Tp T) ℓ
    (by show 0 < Dn (Tp T); unfold Dn; omega) (by show 0 < Lv (Tp T); unfold Lv; omega) (hlev (Tp T))
    (by unfold NA; omega) (ηA_pos n T q) (by linarith) (εA_pos n T q) (ηA_pos n T q).le
    (by show ∑ _j : Fin (Dn (Tp T)), (Sl n (Tp T) : ℝ) + 1 ≤ ((Dn (Tp T) * Sl n (Tp T) + 1 : ℕ) : ℝ); simp)
    (P0_isLaw n T q A hq hq1) (NeZero.pos _) (ηA_pos n T q) rfl (Lt := Ld (Tp T)) (Tp_le_LA T) le_rfl rc₀ (ηA_pos n T q)
    (ηA_le_one n T q) (Lx n T) (Lx n T) (ps := 1 / (n : ℝ)) (q := qf n (Tp T))
    ⟨by positivity, by rw [div_le_one (by exact_mod_cast NeZero.pos n)]; exact_mod_cast NeZero.one_le⟩
    (qf_mem n (Tp T)).1 (qf_mem n (Tp T)).2 (1 / ((Tp T : ℝ) + 1) ^ 2)
    (by convert hB using 2; exact congrArg (@Finset.univ _) (Subsingleton.elim _ _))
  have ht := tails_le n T
  refine le_trans (le_of_eq ?_) (h.trans ?_)
  · rfl
  · have : 2 * (1 / ((Tp T : ℝ) + 1) ^ 2) = 2 / ((Tp T : ℝ) + 1) ^ 2 := by ring
    linarith


open Classical in
set_option maxHeartbeats 2000000 in
/-- **`badTerm_famM` in the exact form of P0258's machine bound** (`regret_le_absorbedP2`, also P0246's): the bad term
there, written for `m = famM n T q A` at horizon `Tp`, arrays `Arr (pp m) Tp` with law `pC m.ps m.q`, loss `sh ℓ`,
`L = Lx`, `v arr = vOK`, `ρ₀ = ρOK`, `c = 0`, `r arr = rOK`, is the same sum (definitional unfolding; no bridge). -/
theorem badTerm_famM_machine (hn : 1 ≤ n) (hq : 0 < q) (hq1 : q ≤ 1 / 32) (ℓ : LossSeq n)
    (rc₀ : RC (famM n T q A).P) :
    ∑ arr, Pool.P0048.wtv (Pool.P0091.pC (famM n T q A).ps (famM n T q A).q) arr *
      Pool.P0246.badTermP (famM n T q A).P (Pool.P0206.sh ℓ)
        (Pool.P0082.ωsC (famM n T q A).P.E (Tp T) (famM n T q A).P.D (famM n T q A).Lf (famM n T q A).P.K arr)
        (Pool.P0082.φC (Tp T) (famM n T q A).P.D (famM n T q A).Lf (famM n T q A).P.K arr) rc₀ (Tp T) (Lx n T)
        (Pool.P0243.vOK (P1 n T q A) (ηA n T q) (LA T) (NA n T q) (NA n T q) (ηA n T q) (wEA n T q A)
          (Pool.P0225.ρStar (ηA n T q) (LA T) (NA n T q) (NA n T q) (ηA n T q) (wEA n T q A) (εA n T q))
          (Pool.P0206.sh ℓ)
          (Pool.P0082.ωsC (famM n T q A).P.E (Tp T) (famM n T q A).P.D (famM n T q A).Lf (famM n T q A).P.K arr)
          (Pool.P0082.φC (Tp T) (famM n T q A).P.D (famM n T q A).Lf (famM n T q A).P.K arr) rc₀ (Tp T)
          (ηA n T q))
        (Pool.P0243.ρOK (ηA n T q) (LA T) (ηA n T q) (wEA n T q A) (ι := CpG n (Tp T)) (Tp T) (εA n T q)
          (ηA n T q) (Lx n T)) 0
        (Pool.P0243.rOK (P1 n T q A) (ηA n T q) (LA T) (NA n T q) (NA n T q) (ηA n T q) (wEA n T q A)
          (Pool.P0225.ρStar (ηA n T q) (LA T) (NA n T q) (NA n T q) (ηA n T q) (wEA n T q A) (εA n T q))
          (Pool.P0206.sh ℓ)
          (Pool.P0082.ωsC (famM n T q A).P.E (Tp T) (famM n T q A).P.D (famM n T q A).Lf (famM n T q A).P.K arr)
          (Pool.P0082.φC (Tp T) (famM n T q A).P.D (famM n T q A).Lf (famM n T q A).P.K arr) rc₀ (Tp T)
          (εA n T q) (ηA n T q) (Lx n T)) ≤
      2 / ((Tp T : ℝ) + 1) ^ 2 + 1 / ((Tp T : ℝ) + 1) :=
  badTerm_famM n T q A hn hq hq1 (Pool.P0206.sh ℓ) rc₀

end Pool.P0293
