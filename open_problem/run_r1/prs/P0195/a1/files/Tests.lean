import Pool.P0195.MgfConc
import Pool.P0158.Tests

/-! Tests for the exponential-moment route. -/

open Finset Real

namespace Pool.P0195.Tests

open Pool.P0092 Pool.P0139 Pool.P0158 Pool.P0195

/-- **Positive control (the point of the PR).** A unit of `B = 3` rounds; in each round a slot is hit with
probability `1/4` and the slot estimate of a loss `1` is `4·1[hit]`, so the round error `g = 4·1[hit] − 1` is
centred and `≤ 3`. The unit error is up to `9`, so P0158's `IncrV` needs range `9` and allows only `κ ≤ 1/9`;
`prod_mgf` gives the exponential-moment bound at `κ = 1/3`, i.e. at the round range. -/
theorem unit_mgf_round_range :
    ∑ z : Fin 3 → Bool, (∏ t, (fun y : Bool => if y then (1 / 4 : ℝ) else 3 / 4) (z t)) *
        exp ((1 / 3) * ∑ t, (fun (_ : Fin 3) (y : Bool) => if y then (3 : ℝ) else -1) t (z t)) ≤
      exp ((1 / 3) ^ 2 * ∑ t : Fin 3, ∑ y : Bool, (fun y : Bool => if y then (1 / 4 : ℝ) else 3 / 4) y *
        (fun (_ : Fin 3) (y : Bool) => if y then (3 : ℝ) else -1) t y ^ 2) :=
  prod_mgf (Y := Bool) (B := 3) (fun y : Bool => if y then (1 / 4 : ℝ) else 3 / 4)
    (fun y => by cases y <;> norm_num) (by rw [Fintype.sum_bool]; norm_num)
    (fun (_ : Fin 3) (y : Bool) => if y then (3 : ℝ) else -1)
    (fun t => by rw [Fintype.sum_bool]; norm_num) (κ := 1 / 3)
    (fun t y _ => by cases y <;> norm_num)

/-- **Negative control: the range condition is needed.** One round with `w = (1 − ε, ε)`, `ε = 10⁻⁴`, and the centred
term `g = (−εc, (1 − ε)c)`, `c = 100`. At `κ = 1`, `κ·g ≤ 1` fails on the rare outcome, and the conclusion of the
one-round bound fails: `E[e^g] > e^{E[g²]}` (left side `≥ ε·e^{99.99} > 400`, right side `= e^{0.9999} < 3`). -/
theorem range_needed :
    (∑ y : Bool, (if y then (1 / 10000 : ℝ) else 9999 / 10000) * (if y then (9999 / 100 : ℝ) else -1 / 100) = 0) ∧
    ¬ (∑ y : Bool, (if y then (1 / 10000 : ℝ) else 9999 / 10000) *
          exp (1 * (if y then (9999 / 100 : ℝ) else -1 / 100)) ≤
        exp (1 ^ 2 * ∑ y : Bool, (if y then (1 / 10000 : ℝ) else 9999 / 10000) *
          (if y then (9999 / 100 : ℝ) else -1 / 100) ^ 2)) := by
  refine ⟨by rw [Fintype.sum_bool]; norm_num, fun h => ?_⟩
  simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, one_mul, one_pow] at h
  have hE : exp ((1 / 10000 : ℝ) * (9999 / 100) ^ 2 + 9999 / 10000 * (-1 / 100) ^ 2) < 3 := by
    have h1 : (1 / 10000 : ℝ) * (9999 / 100) ^ 2 + 9999 / 10000 * (-1 / 100) ^ 2 ≤ 1 := by norm_num
    calc exp _ ≤ exp 1 := exp_le_exp.mpr h1
      _ < 3 := by have := Real.exp_one_lt_d9; linarith
  have hbig : (9999 / 100 : ℝ) ^ 4 / ((Nat.factorial 4 : ℕ) : ℝ) ≤ exp (9999 / 100) :=
    Real.pow_div_factorial_le_exp (x := (9999 / 100 : ℝ)) (by norm_num) 4
  have hf : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [hf] at hbig
  have hpos : 0 ≤ (9999 / 10000 : ℝ) * exp (-1 / 100) := by positivity
  nlinarith [hbig, hE, hpos]

open Classical in
/-- **`prob_not_goodV_mgf` instantiates** (through `mgfUp_of_incrV`) on P0158's slot example with clock-varying rates
(`Pool.P0158.Tests.slot_incrV`), giving P0158's own bound for the same good event. -/
theorem slot_goodV_mgf (L : ℝ) (hL : 0 < L) (T : ℕ) (gate : (s : ℕ) → (Fin s → Fin 4) → Bool) :
    (∑ ω : Fin T → Fin 4, wgt Pool.P0158.Tests.ν4 ω *
        if GoodV (fun s ω => Pool.P0158.Tests.Ys s ω - 1) gate Pool.P0158.Tests.cs
          (rmax1 Pool.P0158.Tests.cs) L T ω then (0 : ℝ) else 1) ≤
      2 * ((T : ℝ) + 1) ^ 2 * exp (-L) := by
  obtain ⟨hI, hlow⟩ := Pool.P0158.Tests.slot_incrV
  have hn : IncrV Pool.P0158.Tests.ν4 (fun s ω => -(Pool.P0158.Tests.Ys s ω - 1)) Pool.P0158.Tests.cs
      Pool.P0158.Tests.cs :=
    { up := fun s ω z => by
        have := hlow s ω z
        have hc : (1 : ℝ) ≤ Pool.P0158.Tests.cs s := by
          unfold Pool.P0158.Tests.cs Pool.P0158.Tests.k; split_ifs <;> norm_num
        linarith
      mean := fun s ω => by
        simp only [mul_neg, Finset.sum_neg_distrib]; rw [hI.mean s ω]; simp
      var := fun s ω => by simpa only [neg_sq] using hI.var s ω }
  exact prob_not_goodV_mgf _ _ gate (mgfUp_of_incrV _ _ hI) (mgfUp_of_incrV _ _ hn)
    (fun s => by unfold Pool.P0158.Tests.cs; have := Pool.P0158.Tests.k_pos s; positivity)
    _ (fun a b => rmax1_pos _ a b) (fun a b s h1 h2 => le_rmax1 _ h1 h2) hL T

end Pool.P0195.Tests
