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

/-! ### `mgfUp_of_rounds` on a concrete unit law, fed into `prob_not_goodV_mgf` -/

/-- Round weights: a slot hit with probability `1/4`. -/
noncomputable def wB : Bool → ℝ := fun y => if y then 1 / 4 else 3 / 4

theorem wB_nonneg (y : Bool) : 0 ≤ wB y := by unfold wB; cases y <;> norm_num

theorem sum_wB : ∑ y, wB y = 1 := by rw [Fintype.sum_bool]; unfold wB; norm_num

theorem sum_prod_wB : ∑ zc : Fin 3 → Bool, ∏ t, wB (zc t) = 1 := by
  rw [← Fintype.prod_sum (fun (_ : Fin 3) y => wB y), sum_wB]; simp

/-- The law of one unit: three independent rounds with weights `wB` (a product PMF on `Fin 3 → Bool`). -/
noncomputable def νU3 : PMF (Fin 3 → Bool) :=
  PMF.ofFintype (fun zc => ENNReal.ofReal (∏ t, wB (zc t))) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun zc _ => Finset.prod_nonneg fun t _ => wB_nonneg _), sum_prod_wB,
      ENNReal.ofReal_one])

theorem νU3_toReal (zc : Fin 3 → Bool) : (νU3 zc).toReal = ∏ t, wB (zc t) := by
  simp only [νU3, PMF.ofFintype_apply]
  exact ENNReal.toReal_ofReal (Finset.prod_nonneg fun t _ => wB_nonneg _)

/-- Per-round centred error of a slot estimate of a loss `1` at rate `1/4`: `4·1[hit] − 1 ∈ {−1, 3}`. -/
noncomputable def gB : Bool → ℝ := fun y => if y then 3 else -1

/-- The unit error: the sum of the three round errors (unit range `9`). -/
noncomputable def DU : (s : ℕ) → (Fin (s + 1) → Fin 3 → Bool) → ℝ := fun s ω => ∑ t, gB (ω (Fin.last s) t)

theorem DU_snoc (s : ℕ) (ω : Fin s → Fin 3 → Bool) (zc : Fin 3 → Bool) :
    DU s (Fin.snoc ω zc) = ∑ t, gB (zc t) := by simp [DU]

theorem var_U : ∑ _t : Fin 3, ∑ y, wB y * gB y ^ 2 = 9 := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.sum_bool]; unfold wB gB; norm_num

theorem var_U_neg : ∑ _t : Fin 3, ∑ y, wB y * (-gB y) ^ 2 = 9 := by
  simp only [neg_sq]; exact var_U

/-- **`mgfUp_of_rounds` instantiated** (product law `hν`, decomposition `hD`): the unit error satisfies `MgfUp` with the
ROUND range `3` and variance `9`. -/
theorem DU_mgf : MgfUp νU3 DU (fun _ => 3) (fun _ => 9) :=
  mgfUp_of_rounds νU3 wB wB_nonneg sum_wB νU3_toReal DU (fun _ _ _ y => gB y) DU_snoc
    (fun _ _ _ => by rw [Fintype.sum_bool]; unfold wB gB; norm_num)
    (fun _ _ _ y _ => by unfold gB; cases y <;> norm_num)
    (fun _ _ => var_U.le)

/-- The same for `−DU` (round terms `{1, −3} ≤ 3`). -/
theorem DU_neg_mgf : MgfUp νU3 (fun s ω => -DU s ω) (fun _ => 3) (fun _ => 9) :=
  mgfUp_of_rounds νU3 wB wB_nonneg sum_wB νU3_toReal (fun s ω => -DU s ω) (fun _ _ _ y => -gB y)
    (fun s ω zc => by rw [DU_snoc, Finset.sum_neg_distrib])
    (fun _ _ _ => by rw [Fintype.sum_bool]; unfold wB gB; norm_num)
    (fun _ _ _ y _ => by unfold gB; cases y <;> norm_num)
    (fun _ _ => var_U_neg.le)

open Classical in
/-- **Fed into `prob_not_goodV_mgf`**: the two-sided good event of the unit errors, with the round range `ρ = 3`
(P0158's `IncrV` would need the unit range `9`), fails with probability `≤ 2(T+1)²e^{−L}`. -/
theorem unit_goodV (L : ℝ) (hL : 0 < L) (T : ℕ) (gate : (s : ℕ) → (Fin s → Fin 3 → Bool) → Bool) :
    (∑ ω : Fin T → Fin 3 → Bool, wgt νU3 ω *
        if GoodV DU gate (fun _ => 9) (fun _ _ => 3) L T ω then (0 : ℝ) else 1) ≤
      2 * ((T : ℝ) + 1) ^ 2 * exp (-L) :=
  prob_not_goodV_mgf νU3 DU gate DU_mgf DU_neg_mgf (fun _ => by norm_num) _ (fun _ _ => by norm_num)
    (fun _ _ _ _ _ => le_rfl) hL T

/-- The unit error does reach the unit range `9` (all three rounds hit), so the round range is a real gain. -/
theorem DU_reaches_nine : DU 0 (Fin.snoc (fun i : Fin 0 => i.elim0) (fun _ => true)) = 9 := by
  rw [DU_snoc]; simp [gB]; norm_num

end Pool.P0195.Tests
