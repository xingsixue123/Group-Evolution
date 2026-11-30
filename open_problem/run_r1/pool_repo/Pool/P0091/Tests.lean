import Pool.P0091.Exp
import Pool.P0065.Tests

/-!
# Tests for the threaded expected-regret assembly

Instance: copy type `Fin 4`, copy `c` enters at unit `c / 2` in thread `c % 2` (entries are monotone, as
P0073 needs), two threads with epochs of 2 and 1 units (P0065's `Bx`), `NE = 2`, schedule `levTh 0 Bx`,
`Lv = 2`, `Lt = 0`, `R = 1`, `θ = 0`, all losses and the learner `0`.

* `piS_geT_instance`: P0085's slot count gives the opportunity probability bound on this instance.
* `expected_regretT_instance` (positive control): every hypothesis of `expected_regretT` is discharged
  (`K = 10` filter iterations, `ps = 1/2`, `q = 0`, `s0 = 4`, `S = 16`, `M0 = 16`), so the closed form is
  not vacuous.
* `piS_le_ps` (negative control for the opportunity): the opportunity always contains the sampling bit,
  so its probability is at most `ps`; the bound of `piS_geT` cannot exceed that.
-/

namespace Pool.P0091.Tests

open Pool.P0065 Pool.P0065.Tests Pool.P0082 Pool.P0048 Pool.P0091

attribute [local instance] coinFintype

def Em : Fin 4 → ℕ := fun c => c.val / 2
def Tm : Fin 4 → ℕ := fun c => c.val % 2
/-- The comparator copy for thread `j` and entry `a`. -/
def cm : ℕ → ℕ → Fin 4 := fun j a => ⟨(2 * a + j) % 4, Nat.mod_lt _ (by norm_num)⟩

lemma cm_E : ∀ j a, j ≤ 2 - 1 → Bx j ∣ a → a < 2 → Em (cm j a) = a := by
  intro j a hj _ ha
  interval_cases j <;> interval_cases a <;> rfl

lemma cm_thr : ∀ j a, j ≤ 2 - 1 → Bx j ∣ a → a < 2 → Tm (cm j a) = j := by
  intro j a hj _ ha
  interval_cases j <;> interval_cases a <;> rfl

lemma Em_mono : Monotone Em := fun _ _ h => Nat.div_le_div_right (Fin.le_def.1 h)

lemma piS_geT_instance (c : Fin 4) (hc : Em c < 2) (hent : Bx (Tm c) ∣ Em c) :
    (1 / 2 : ℝ) * (1 - 1 / 4) ^ (1 * (2 * (2 * 0 + 2 / 2 ^ 0 + 1))) ≤
      piS (pC (Lt := 0) (1 / 2) (1 / 4)) (oppSet Em Tm 2 Bx (Pool.P0085.levTh 0 Bx) 2 0 1 c hc) oppVal :=
  piS_geT btHyp_example (by norm_num) (by norm_num) (by norm_num) c hc hent
    (Nat.mod_lt _ (by norm_num))

/-- Every hypothesis of `expected_regretT` holds on a concrete instance. -/
example : True := by
  have := expected_regretT (E := Em) (thr0 := Tm) (θ := 0) (R := 1) (K := 10) (D := 2) (Lv := 2) (Bt := Bx)
      (NE := 2) (Lt := 0) (L := 0) btHyp_example le_rfl le_rfl (by decide) (fun _ _ => 0) cm cm_E cm_thr
      (fun _ => 0) (fun _ _ _ _ _ _ => rfl) (fun _ _ => 0) 0 0 0 le_rfl le_rfl le_rfl le_rfl le_rfl
      (fun _ _ _ _ _ _ => by simp) (fun _ _ => by simp) 2 (by norm_num)
      (fun j hj => by
        have : j = 0 := by omega
        subst this; simp [Bx])
      (by norm_num) le_rfl le_rfl (by norm_num) Em_mono 0
      (fun i a b _ _ => by simp [Pool.P0030.Lint, Pool.P0061.cumL]) (by norm_num) 16 0 (by norm_num)
      (by norm_num) (by norm_num) 4 0
      (fun a r _ _ => by
        refine (Finset.sum_eq_zero fun F hF => ?_).le
        have h1 : F.card ≤ 4 := (Finset.card_le_univ F).trans (by simp)
        simp [show ¬ (4 < F.card) from by omega])
      16 (by norm_num) (by norm_num)
  trivial

/-- The opportunity contains the sampling bit, so its probability is at most `ps`. -/
lemma piS_le_ps (c : Fin 4) (hc : Em c < 2) {ps q : ℝ} (hps : 0 ≤ ps) (hps1 : ps ≤ 1) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) :
    piS (pC (Lt := 0) (K := 1) ps q) (oppSet Em Tm 2 Bx (Pool.P0085.levTh 0 Bx) 2 0 1 c hc) oppVal ≤ ps := by
  classical
  unfold oppSet piS
  rw [Finset.prod_insert (by simp)]
  have h1 : ∏ x ∈ ((Finset.univ.filter fun s : Fin 2 × Fin 2 × Fin (0 + 1) × Fin 1 =>
      (s.2.1 : ℕ) = curT Em Tm 2 Bx c s.1 ∧ Pool.P0081.InSlotsT Em Tm 2 Bx (Pool.P0085.levTh 0 Bx) c s.1
        s.2.2.1).image fun s => ((Sum.inr s : SlotC 2 2 0 1), c)), cw (pC ps q x) (oppVal x) ≤ 1 := by
    refine Finset.prod_le_one₀ (fun x _ => ?_) (fun x _ => ?_)
    · rcases x with ⟨s, d⟩; cases s <;> simp [cw, pC, oppVal, Pool.P0073.qOfT] <;> linarith
    · rcases x with ⟨s, d⟩; cases s <;> simp [cw, pC, oppVal, Pool.P0073.qOfT] <;> linarith
  have h0 : cw (pC (Lt := 0) (K := 1) ps q ((Sum.inl ⟨Em c, hc⟩ : SlotC 2 2 0 1), c))
      (oppVal ((Sum.inl ⟨Em c, hc⟩ : SlotC 2 2 0 1), c)) = ps := by
    simp [cw, pC, oppVal, Pool.P0073.qOfT]
  rw [h0]
  calc ps * _ ≤ ps * 1 := mul_le_mul_of_nonneg_left h1 hps
    _ = ps := mul_one ps

end Pool.P0091.Tests
