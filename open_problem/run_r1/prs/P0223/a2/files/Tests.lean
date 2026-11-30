import Pool.P0223.CreditD
import Pool.P0203.Tests

/-! Tests on P0203's test instance `parL` with a positive margin (`Λ = 1`). -/

open Finset Pool.P0001 Pool.P0050 Pool.P0194 Pool.P0203 Pool.P0203.Tests Pool.P0065

namespace Pool.P0223.Tests

/-- `parL` with margin `Λ = 1` (P0194's test instance has `Λ = −1`, which `probe_pathD`'s `hΛ0` excludes). -/
noncomputable abbrev parΛ : ParD 2 (Fin 1) := { parL with Λ := fun _ _ => 1 }

theorem layOK_parΛ : Pool.P0191.LayOK parΛ.sl parΛ.lay := layOK_parL

/-- Negative control for `hΛ0`: P0194's own test instance has a negative margin. -/
theorem parL_margin_neg : ¬ ∀ x c, 0 ≤ parL.Λ x c := by
  intro h; have := h 0 0; norm_num [parL, Pool.P0194.Tests.par] at this

/-- **Non-vacuity of the parameter hypotheses**: `probe_credit_pathD` instantiates on `parΛ` (one copy, one thread,
rate `1/2`); only the run-dependent hypotheses (fits, good events, ALG's interval guarantees) remain. -/
theorem probe_credit_instance (ℓ : LossSeq 2) (φ : ℕ → ℕ → ℕ → Fin parΛ.K → Fin 1 → Bool) (rc0 : RC parΛ)
    (ω : ℕ → RC parΛ) (T : ℕ) (hT : 1 ≤ T) {L : ℝ} (hL : 0 < L)
    (hfit : ∀ t < T, Pool.P0176.Fits parΛ.Lv parΛ.sl (sp parΛ ℓ ω (fun _ => true) φ t))
    (hgS : ∀ x, Pool.P0158.GoodV (DS parΛ ℓ (fun _ => true) φ rc0 x) (gateS parΛ ℓ (fun _ => true) φ rc0 x)
      (rS parΛ x) (Pool.P0158.rmax1 (rS parΛ x)) L T (pre parΛ ω T))
    (hgB : Pool.P0158.GoodV (Pool.P0216.DB parΛ ℓ rc0) (fun _ _ => true) (fun _ => parΛ.cB)
      (Pool.P0158.rmax1 (fun _ => parΛ.cB)) L T (pre parΛ ω T))
    (r : Fin 1 → ℕ → ℝ)
    (hint : ∀ a b, a ≤ b → b ≤ T →
      -Pool.P0154.isum (fun u => bPol parΛ ℓ ω u - aPol parΛ ℓ (fun _ => true) φ ω u) a b ≤
        0 + Pool.P0154.isum (fun _ => (0 : ℝ)) a b + 0 * Real.sqrt ((b : ℝ) - a))
    (hA : ∀ x t, t ≤ T → parΛ.E x < t → (∀ u, parΛ.E x ≤ u → u < t → x ∈ active parΛ ℓ ω (fun _ => true) φ u) →
      Pool.P0154.isum (fun u => aPol parΛ ℓ (fun _ => true) φ ω u) (parΛ.E x) t ≤
        Pool.P0154.isum (fun u => ℓr parΛ ℓ u x) (parΛ.E x) t + r x t) :
    ∑ u ∈ range T, ∑ s : (Σ j : Fin parΛ.D, Fin (parΛ.sl j)),
        parΛ.xr s.1 * (slotVal parΛ ℓ (fun _ => true) φ ω u s - bPol parΛ ℓ ω u) ≤
      ∑ x ∈ univ.filter (fun x => parΛ.E x < T),
          Pool.P0209.rateD parΛ ℓ (fun _ => true) φ ω
              (Pool.P0223.bOf parΛ ℓ (fun _ => true) φ (by norm_num) (by norm_num) (fun _ _ => by norm_num) ω T x - 1) x *
            (Pool.P0223.MOfW parΛ L
              (Pool.P0223.bOf parΛ ℓ (fun _ => true) φ (by norm_num) (by norm_num) (fun _ _ => by norm_num) ω T x) x
              + parΛ.Bmin)
        + (((∑ j : Fin parΛ.D, (parΛ.sl j : ℝ)) * ∑ j : Fin parΛ.D, parΛ.xr j) *
          Pool.P0154.isum (fun u => bPol parΛ ℓ ω u - aPol parΛ ℓ (fun _ => true) φ ω u) 0 T
        + ∑ j : Fin parΛ.D, parΛ.xr j * ((∑ j : Fin parΛ.D, (parΛ.sl j : ℝ)) * 0 *
            (2 * (Pool.P0223.Wj parΛ ℓ (fun _ => true) φ (by norm_num) (by norm_num) (fun _ _ => by norm_num)
              ω T j).card + 1)
          + (∑ j : Fin parΛ.D, (parΛ.sl j : ℝ)) * Pool.P0154.isum (fun _ => (0 : ℝ)) 0 T
          + (∑ j : Fin parΛ.D, (parΛ.sl j : ℝ)) * 0 *
            (Real.sqrt T * Real.sqrt (2 * (Pool.P0223.Wj parΛ ℓ (fun _ => true) φ (by norm_num) (by norm_num)
              (fun _ _ => by norm_num) ω T j).card + 1))
          + ∑ i ∈ Pool.P0223.Wj parΛ ℓ (fun _ => true) φ (by norm_num) (by norm_num) (fun _ _ => by norm_num)
              ω T j, max 0 (r i.1 i.2))) :=
  Pool.P0223.probe_credit_pathD parΛ ℓ (fun _ => true) φ (by norm_num) (by norm_num) (fun _ _ => by norm_num)
    rc0 ω T hT hL (by norm_num) layOK_parΛ (fun _ => by norm_num) (fun i j _ => le_of_eq (by congr 1))
    (by norm_num) (fun _ _ => by norm_num) hfit hgS hgB (fun _ => 0) 0 0 (fun _ => le_rfl) le_rfl le_rfl hint r hA

/-! ## A two-thread instance: the clock produces a genuine jump (credit part) -/

/-- A two-thread variant of P0194's test instance: thread 0 restarts every 2 rounds, thread 1 every round; the copy
enters thread 1 at round 0; rates `x₀ = 1/4 ≥ x₁ = 1/8` (antitone); one slot per thread; margin `Λ = 1`. -/
noncomputable abbrev par2 : ParD 2 (Fin 1) :=
  { Pool.P0194.Tests.par with
    D := 2
    Lv := 2
    thr0 := fun _ => 1
    Bt := fun r => if r = 0 then 2 else 1
    sl := fun _ => 1
    xr := fun j => if j = 0 then 1 / 4 else 1 / 8
    lay := fun _ V _ => if (0 : Fin 1) ∈ V then some 0 else none
    Λ := fun _ _ => 1
    lay_mem := fun _ V _ x h => by
      by_cases h0 : (0 : Fin 1) ∈ V
      · simp only [h0, if_true, Option.some.injEq] at h; rw [← h]; exact h0
      · simp [h0] at h }

theorem canonT_one : canonT par2.D par2.Bt 1 = 1 := by
  unfold canonT
  rw [Nat.find_eq_iff]
  refine ⟨Or.inl (by simp [par2]), fun m hm => ?_⟩
  interval_cases m
  simp [par2]

theorem canonT_two : canonT par2.D par2.Bt 2 = 0 := by
  unfold canonT
  rw [Nat.find_eq_iff]
  exact ⟨Or.inl (by simp [par2]), fun m hm => by omega⟩

/-- **A thread change exists at the clock level**: the copy is in thread 1 at rounds 0 and 1 and in thread 0 from
round 2 on (thread 0's restart), so `(copy, 2)` is a jump into thread 0. -/
theorem curT_jump :
    curT par2.E par2.thr0 par2.D par2.Bt 0 1 = 1 ∧ curT par2.E par2.thr0 par2.D par2.Bt 0 2 = 0 := by
  have h1 : curT par2.E par2.thr0 par2.D par2.Bt 0 1 = 1 := by
    have h := curT_succ (E := par2.E) (thr0 := par2.thr0) (D := par2.D) (Bt := par2.Bt) (c := (0 : Fin 1))
      (x := 0) (by simp [par2])
    simp only [Nat.zero_add] at h
    rw [h, canonT_one]
    simp [curT, par2]
  refine ⟨h1, ?_⟩
  have h := curT_succ (E := par2.E) (thr0 := par2.thr0) (D := par2.D) (Bt := par2.Bt) (c := (0 : Fin 1))
    (x := 1) (by simp [par2])
  simp only [show (1 : ℕ) + 1 = 2 from rfl] at h
  rw [h, h1, canonT_two]
  rfl

/-- `canonT_of_mem_Wj`'s clock fact on the instance: the jump round has canonical thread equal to the destination. -/
theorem jump_round_canon : canonT par2.D par2.Bt 2 = 0 := canonT_two

/-- `jump_unique` on the instance: round 2 is the ONLY round at which the copy enters thread 0. -/
theorem only_jump (t : ℕ) (ht : 0 < t) (hj : curT par2.E par2.thr0 par2.D par2.Bt 0 t = 0)
    (hn : curT par2.E par2.thr0 par2.D par2.Bt 0 (t - 1) ≠ 0) : t = 2 :=
  jump_unique par2 0 (j := 0) (show par2.E 0 < t by simpa [par2] using ht) (show par2.E 0 < 2 by simp [par2]) hj hn
    curT_jump.2 (by rw [show 2 - 1 = 1 from rfl, curT_jump.1]; decide)

/-- The rate hypotheses of `jmp_bounds` hold on the instance, and the jump into thread 0 has the value
`x₀ − x₁ = 1/8 ∈ (0, x₀]`, i.e. it is a genuine, positive rate increase. -/
theorem rates_jump :
    (∀ j, 0 < par2.xr j) ∧ (∀ i j : Fin par2.D, i ≤ j → par2.xr j ≤ par2.xr i) ∧
      par2.xr 0 - par2.xr 1 = 1 / 8 ∧ 0 < par2.xr 0 - par2.xr 1 ∧ par2.xr 0 - par2.xr 1 ≤ par2.xr 0 := by
  refine ⟨fun j => by fin_cases j <;> norm_num [par2], fun i j hij => ?_, by norm_num [par2], by norm_num [par2],
    by norm_num [par2]⟩
  fin_cases i <;> fin_cases j <;> simp_all [par2] <;> norm_num

/-- Layout hypothesis of `probe_credit_pathD` on the two-thread instance. -/
theorem layOK_par2 : Pool.P0191.LayOK par2.sl par2.lay where
  one j V x _ hx := by
    have hx0 : x = 0 := Subsingleton.elim _ _
    subst hx0
    simp [par2, hx]
  mem j V k y h := par2.lay_mem j V k y h

/-- The remaining parameter hypotheses of `probe_credit_pathD` hold on the two-thread instance (with `rates_jump` and
`layOK_par2`, all parameter-level hypotheses do). -/
theorem params_par2 : 0 < par2.D ∧ 0 < par2.Lv ∧ (∀ r a, par2.lev r a + 1 < par2.Lv) ∧ 0 < par2.Bmin ∧
    0 ≤ par2.cB ∧ ∀ x c, 0 ≤ par2.Λ x c := by
  refine ⟨by norm_num [par2], by norm_num [par2], fun _ _ => by norm_num [par2, Pool.P0194.Tests.par],
    by norm_num [par2, Pool.P0194.Tests.par], by norm_num [par2, Pool.P0194.Tests.par], fun _ _ => by norm_num [par2]⟩

end Pool.P0223.Tests
