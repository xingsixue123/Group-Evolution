import Pool.P0200.ExtCount
import Pool.P0185.Tests

/-!
# Tests for P0200

* `permActUnit`: P0185's own setting (unit coins are the slot coins, no external part, weights `wU`) is an instance
  of `PermAct`, and a fixed rule is a causal family (`causal_const`): the external-rule law and count contain P0176/
  P0185's fixed-rule versions.
* `extE_two`, `extE_after` (unit tests): the external history of a coin prefix and its default after the prefix.
* `not_causal_peek` (negative control): a family whose rule at unit `a` reads the external history at `a + 1` is
  NOT causal.
* `law_unit` (positive control): the in-law step at `T = 1`, one thread with two slots, a copy `c = 0` among two
  copies, with a rule that reads the external part.
* `permActBase` (the intended P0194 shape): a unit coin of one round carries a flag, and the external part is
  "this round is a non-slot round AND the flag is set" (a BASE round), so the external part is CORRELATED with the
  slot part; `PermAct` still holds because slot permutations fix the non-slot round.
* `count_bad_X_closed` instantiation (joint satisfiability) on P0185's second test instance with the same correlated
  coin (53 slots at rate 1/106; `ps = 1`, so the counted set is empty and the inequality is trivial there).
* `count_bad_X_base` (joint positive control for the headline count): `count_bad_X` instantiated with that
  correlated coin and a rule that retires on BASE rounds, on P0185's two-copy test instance (an instantiation check
  only: the right-hand side exceeds the trivial bound `D·NE`).
-/

namespace Pool.P0200.Tests

open Pool.P0176 Pool.P0200

/-- P0185's setting: the unit coins are the slot coins themselves and nothing is external. -/
def permActUnit {D : ℕ} (sl : Fin D → ℕ) (B : ℕ) (xr : Fin D → ℝ) (w0 : ℝ) :
    PermAct sl B (fun z : Fin B → RT D sl => z) (fun _ => ()) (wU sl B xr w0) where
  act τ := Equiv.piCongrRight fun _ => permRT sl τ
  zOf_act _ _ := rfl
  ext_act _ _ := rfl
  μ_act τ z := by
    unfold wU
    exact Finset.prod_congr rfl fun t _ => wRT_perm sl xr w0 τ (z t)

/-- A fixed rule is a causal family. -/
theorem causal_const {ι X : Type} (rh : ℕ → ι → (ℕ → ℝ) → Bool) :
    Causal (fun (_ : ℕ → X) => rh) := fun _ _ _ _ => rfl

theorem extE_two : extE (fun b : Bool => b) false (fun i : Fin 2 => decide (i = 1)) 1 = true := by decide

theorem extE_after : extE (fun b : Bool => b) false (fun _ : Fin 2 => true) 5 = false := by decide

/-- Negative control: peeking at the next unit's external part is not causal. -/
theorem not_causal_peek :
    ¬ Causal (fun (e : ℕ → Bool) (a : ℕ) (_ : Fin 1) (_ : ℕ → ℝ) => e (a + 1)) := by
  intro h
  have := congrFun (congrFun (h (fun _ => false) (fun v => decide (v = 1)) 0 (fun v hv => by
    have : v = 0 := by omega
    subst this; rfl)) 0) (fun _ => 0)
  simp at this

/-- One thread with two slots. -/
def sl1 : Fin 1 → ℕ := fun _ => 2

open Classical in
/-- Positive control: the in-law step on a small instance with an external-reading rule (retire copy `x` at unit `a`
iff the unit's external bit is set). -/
theorem law_unit (G : (ℕ → Pool.P0156.GSt (Fin 2) (Finset (Fin 2))) → Prop) :
    let rhX : (ℕ → Bool) → ℕ → Fin 2 → (ℕ → ℝ) → Bool := fun e a _ _ => e a
    let Y := (Fin 1 → RT 1 sl1) × Bool
    let A : PermAct sl1 1 (fun y : Y => y.1) (fun y : Y => y.2) (fun y : Y => wU sl1 1
        (fun _ => (1 : ℝ) / 4) (1 / 2) y.1 / 2) :=
      { act := fun τ => Equiv.prodCongr (Equiv.piCongrRight fun _ => permRT sl1 τ) (Equiv.refl _)
        zOf_act := fun _ _ => rfl
        ext_act := fun _ _ => rfl
        μ_act := fun τ y => by
          show wU _ 1 _ _ (fun t => permRT _ τ (y.1 t)) / 2 = _
          unfold wU
          congr 1
          exact Finset.prod_congr rfl fun t _ => wRT_perm _ _ _ τ (y.1 t) }
    (∑ ω : Fin 1 → Y, Pool.P0070.wR (fun y : Y => wU sl1 1 (fun _ => (1 : ℝ) / 4) (1 / 2) y.1 / 2) ω *
        (if NoOverflowD 1 sl1 (fun _ => 0) (fun _ => 0) (fun _ => 1) (fun _ => true) 1
              (trajD 1 sl1 1 1 (fun _ => (1 : ℝ) / 4) (fun _ _ => 1) (rhX (extE (fun y : Y => y.2) false ω))
                (fun _ => 0) (fun _ => 0) 1 1 1 (fun _ => 1) (fun _ _ => 0) (fun _ => true) (fun _ _ _ _ _ => false)
                (sortLay sl1) 1 (zE sl1 1 (fun y : Y => y.1) ω)) ∧
            G (trajD 1 sl1 1 1 (fun _ => (1 : ℝ) / 4) (fun _ _ => 1) (rhX (extE (fun y : Y => y.2) false ω))
                (fun _ => 0) (fun _ => 0) 1 1 1 (fun _ => 1) (fun _ _ => 0) (fun _ => true) (fun _ _ _ _ _ => false)
                (sortLay sl1) 1 (zE sl1 1 (fun y : Y => y.1) ω)) then 1 else 0)) =
      ∑ ω : Fin 1 → Y, Pool.P0070.wR (fun y : Y => wU sl1 1 (fun _ => (1 : ℝ) / 4) (1 / 2) y.1 / 2) ω *
        (if NoOverflowD 1 sl1 (fun _ => 0) (fun _ => 0) (fun _ => 1) (fun _ => true) 1
              (trajD 1 sl1 1 1 (fun _ => (1 : ℝ) / 4) (fun _ _ => 1) (rhX (extE (fun y : Y => y.2) false ω))
                (fun _ => 0) (fun _ => 0) 1 1 1 (fun _ => 1) (fun _ _ => 0) (fun _ => true) (fun _ _ _ _ _ => false)
                (lastLay sl1 0) 1 (zE sl1 1 (fun y : Y => y.1) ω)) ∧
            G (trajD 1 sl1 1 1 (fun _ => (1 : ℝ) / 4) (fun _ _ => 1) (rhX (extE (fun y : Y => y.2) false ω))
                (fun _ => 0) (fun _ => 0) 1 1 1 (fun _ => 1) (fun _ _ => 0) (fun _ => true) (fun _ _ _ _ _ => false)
                (lastLay sl1 0) 1 (zE sl1 1 (fun y : Y => y.1) ω)) then 1 else 0) := by
  intro rhX Y A
  exact law_sort_last_X 1 sl1 1 1 (fun _ => (1 : ℝ) / 4) (fun _ _ => 1) (fun _ => 0) (fun _ => 0) 1 1 1
    (fun _ => 1) (fun _ _ => 0) (fun _ => true) (fun _ _ _ _ _ => false) (fun y : Y => y.1) (fun y : Y => y.2) false
    rhX _ (fun e e' a h => by funext x hh; exact h a le_rfl) A 0 1 G

/-- **The intended correlated shape** (P0194's BASE rounds): one round per unit, the coin is the round's type and a
flag, and the external part is "non-slot round with the flag set". Slot permutations fix the non-slot round, so the
external part is preserved although it is not independent of the slot part. -/
def permActBase {D : ℕ} (sl : Fin D → ℕ) (xr : Fin D → ℝ) (w0 : ℝ) :
    PermAct sl 1 (fun y : (Fin 1 → RT D sl) × Bool => y.1)
      (fun y : (Fin 1 → RT D sl) × Bool => (y.1 0).isNone && y.2)
      (fun y : (Fin 1 → RT D sl) × Bool => wU sl 1 xr w0 y.1 / 2) where
  act τ := Equiv.prodCongr (Equiv.piCongrRight fun _ => permRT sl τ) (Equiv.refl _)
  zOf_act _ _ := rfl
  ext_act τ y := by
    rcases y with ⟨z, b⟩
    show ((permRT sl τ (z 0)).isNone && b) = ((z 0).isNone && b)
    generalize z 0 = r
    rcases r with _ | r <;> rfl
  μ_act τ y := by
    show wU sl 1 xr w0 (fun t => permRT sl τ (y.1 t)) / 2 = _
    unfold wU
    congr 1
    exact Finset.prod_congr rfl fun t _ => wRT_perm sl xr w0 τ (y.1 t)

theorem sum_μBase {D : ℕ} (sl : Fin D → ℕ) (xr : Fin D → ℝ) (w0 : ℝ)
    (h : ∑ z : Fin 1 → RT D sl, wU sl 1 xr w0 z = 1) :
    ∑ y : (Fin 1 → RT D sl) × Bool, wU sl 1 xr w0 y.1 / 2 = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, add_halves]
  exact h

/-- **Joint positive control for `count_bad_X`** with the correlated BASE-round coin and a rule that retires every
member at a BASE round, on P0185's test instance (`ι = Fin 2`, `D = 1`, `Lv = 2`, `NE = 2`, fair sampling/filter
coins, one slot of rate `1/2`). An instantiation only: the bound exceeds the trivial `D·NE`. -/
example (θ : ℝ) (R K Lt S : ℕ) (Bm : ℝ) (ℓr : ℕ → Fin 2 → ℝ) :=
  count_bad_X (ι := Fin 2) (NE := 2) (Lt := Lt) (fun i => i.val) (fun _ => 0) θ R K 1 2 (fun _ => 1)
    (fun _ _ => 0) (fun _ => 1) 1 Bm (fun _ => (1 : ℝ) / 2) ℓr
    (fun y : (Fin 1 → RT 1 (fun _ => 1)) × Bool => y.1)
    (fun y : (Fin 1 → RT 1 (fun _ => 1)) × Bool => (y.1 0).isNone && y.2) false
    (fun e a _ _ => e a)
    (fun y : (Fin 1 → RT 1 (fun _ => 1)) × Bool => wU (fun _ => 1) 1 (fun _ => (1 : ℝ) / 2) (1 / 2) y.1 / 2)
    (fun e e' a h => by funext x hh; exact h a le_rfl)
    (permActBase (fun _ => 1) (fun _ => (1 : ℝ) / 2) (1 / 2))
    (fun y => by
      refine div_nonneg (Finset.prod_nonneg fun t _ => ?_) (by norm_num)
      rcases y.1 t with _ | ⟨j, k⟩ <;> simp [wRT])
    (sum_μBase _ _ _ (Pool.P0185.sum_wU_one _ _ _ _ Pool.P0185.Tests.wRT_sum_half))
    ⟨by norm_num, fun _ => by norm_num, fun r hr => by omega, rfl⟩ (by norm_num) (fun _ _ => by norm_num)
    (fun _ a => ⟨a % 2, Nat.mod_lt _ (by norm_num)⟩)
    (fun j a _ _ ha => by simp [Nat.mod_eq_of_lt ha])
    (fun j a hj _ _ => show 0 = j by omega)
    (fun _ => (1 : ℝ) / 2) (fun _ => by norm_num) (fun _ => by norm_num)
    (((1 : ℝ) / 2) ^ Fintype.card (Pool.P0082.SlotC 2 1 Lt K × Fin 2)) (by positivity)
    (pow_le_one₀ (by norm_num) (by norm_num))
    (fun j a h => Pool.P0082.Tests.piS_half_ge _ _) S

/-- **Joint satisfiability of `count_bad_X_closed`** with the correlated BASE-round coin, on P0185's second test
instance (`ι = Fin 2`, `NE = 2`, `D = 1`, `Lv = 2`, one thread of 53 slots at rate 1/106, `ps = 1`, `q = 0`). An
instantiation only (with `ps = 1` the counted set is empty). -/
example (ℓr : ℕ → Fin 2 → ℝ) (hℓ0 : ∀ u x, 0 ≤ ℓr u x) (hℓ1 : ∀ u x, ℓr u x ≤ 1) :=
  count_bad_X_closed (ι := Fin 2) (fun c => c.val) (fun _ => 0) 212 1 20 1 2 (fun _ => 1) (fun _ => 53) 1 0
    (fun _ => (1 : ℝ) / 106) ℓr
    (fun y : (Fin 1 → RT 1 (fun _ => 53)) × Bool => y.1)
    (fun y : (Fin 1 → RT 1 (fun _ => 53)) × Bool => (y.1 0).isNone && y.2) false
    (fun e a _ _ => e a)
    (fun y : (Fin 1 → RT 1 (fun _ => 53)) × Bool => wU (fun _ => 53) 1 (fun _ => (1 : ℝ) / 106) (1 / 2) y.1 / 2)
    (NE := 2) (Lt := 0)
    (fun e e' a h => by funext x hh; exact h a le_rfl)
    (permActBase (fun _ => 53) (fun _ => (1 : ℝ) / 106) (1 / 2))
    (fun y => by
      refine div_nonneg (Finset.prod_nonneg fun t _ => ?_) (by norm_num)
      rcases y.1 t with _ | ⟨j, k⟩ <;> simp [wRT])
    (sum_μBase _ _ _ (Pool.P0185.sum_wU_one _ _ _ _ Pool.P0185.Tests2.wRT_sum_53))
    ⟨by norm_num, fun _ => by norm_num, fun r hr => by omega, rfl⟩ (Ld := 0) (by norm_num) le_rfl
    (fun _ a => ⟨a % 2, Nat.mod_lt _ (by norm_num)⟩)
    (fun _ a _ _ ha => by show a % 2 = a; exact Nat.mod_eq_of_lt ha)
    (fun _ a hj _ _ => by show 0 = _; omega)
    (by norm_num) le_rfl le_rfl (by norm_num) (fun a b h => by simpa using h) (xmin := 1 / 106) (by norm_num)
    (fun _ => le_rfl) hℓ0 hℓ1 le_rfl (by norm_num) le_rfl (by norm_num) 16 0 (by norm_num) (by norm_num)
    (by norm_num) 2 0
    (fun a r _ _ => by
      refine le_of_eq (Finset.sum_eq_zero fun F _ => ?_)
      have hF : F.card ≤ 2 := by
        have := Finset.card_le_univ F; simpa using this
      rw [ite_eq_right_iff.2 (fun h => absurd h (by omega)), mul_zero])
    16 (by norm_num) (by norm_num) (fun _ => by norm_num)

end Pool.P0200.Tests
