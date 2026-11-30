import Pool.P0200.ExtCount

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

end Pool.P0200.Tests
