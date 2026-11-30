import Pool.P0088.SlotProcess

/-! Tests for `Pool.P0088`. -/

open Finset Pool.P0052

namespace Pool.P0088.Tests

/-- Copy-last order puts the designated copy last. -/
example : ordLast (0 : Fin 3) {0, 1, 2} = [1, 2, 0] := by
  have h : ({0, 1, 2} : Finset (Fin 3)).erase 0 = insert 1 {2} := by decide
  simp only [ordLast, h]
  rw [Finset.sort_insert (r := (· ≤ ·)) (by decide) (by decide), Finset.sort_singleton]
  decide

/-- Plain order is entry order. -/
example : ordPlain ({0, 1, 2} : Finset (Fin 3)) = [0, 1, 2] := by
  simp only [ordPlain]
  rw [Finset.sort_insert (r := (· ≤ ·)) (by decide) (by decide),
    Finset.sort_insert (r := (· ≤ ·)) (by decide) (by decide), Finset.sort_singleton]

/-- If the copy is absent, copy-last order is plain order. -/
example : ordLast (0 : Fin 3) {1, 2} = ordPlain {1, 2} := by
  have h : ({1, 2} : Finset (Fin 3)).erase 0 = {1, 2} := by decide
  simp only [ordLast, ordPlain, h]
  rw [if_neg (by decide), List.append_nil]

/-- Overflow: with more members than slots, nothing is observed. -/
example : obs 1 ordPlain ({0, 1} : Finset (Fin 2)) = [] := by
  simp only [obs]; rw [if_neg (by decide)]

/-- **Negative control.** Without the copy-last convention, removing a copy shifts the others' slots: in plain
order, slot `0` holds copy `0` when copy `0` is present and copy `1` when it is not. So plain-order runs with and
without the copy are not slot-by-slot comparable, which is why `runO_erase` uses `ordLast`. -/
example : (ordPlain ({0, 1} : Finset (Fin 2)))[0]? ≠ (ordPlain (({0, 1} : Finset (Fin 2)).erase 0))[0]? := by
  have h : ({0, 1} : Finset (Fin 2)).erase 0 = {1} := by decide
  rw [h]
  simp only [ordPlain]
  rw [Finset.sort_insert (r := (· ≤ ·)) (by decide) (by decide), Finset.sort_singleton]
  decide

/-- With copy-last order the other copies keep their slots (`ordLast_getElem?_eq_some` on an instance). -/
example : (ordLast (0 : Fin 2) {0, 1})[0]? = some 1 ↔
    (ordPlain (({0, 1} : Finset (Fin 2)).erase 0))[0]? = some 1 :=
  ordLast_getElem?_eq_some 0 _ 0 (by decide)

/-- **Non-vacuity of `runO_erase`.** Its hypotheses hold on a non-degenerate instance: two copies with entry
epochs `0` and `1`, both sampled in the copy run, copy `0` passive (all filter bits false), the other copy's filter
bits all `true`, two slots (so the cap holds), arbitrary losses and slot draws. -/
example (ℓ : ℕ → Fin 2 → ℝ) (y : ℕ → ℕ) (A : ℕ) :
    ∀ a ≤ A, (∀ j, ((runO (fun c : Fin 2 => (c : ℕ)) 0 2 1 (fun c => c) ℓ 3 2 (fun _ => 0) (ordLast 0)
        (fun _ => true) (fun _ _ _ x => decide (x ≠ 0)) y a).P j).erase 0 =
        (runO (fun c : Fin 2 => (c : ℕ)) 0 2 1 (fun c => c) ℓ 3 2 (fun _ => 0) ordPlain
        (fun x => decide (x ≠ 0)) (fun _ _ _ x => decide (x ≠ 0)) y a).P j) ∧
      AgreeOffC 0 (fun x e => (runO (fun c : Fin 2 => (c : ℕ)) 0 2 1 (fun c => c) ℓ 3 2 (fun _ => 0) (ordLast 0)
        (fun _ => true) (fun _ _ _ x => decide (x ≠ 0)) y a).Ch e x)
        (fun x e => (runO (fun c : Fin 2 => (c : ℕ)) 0 2 1 (fun c => c) ℓ 3 2 (fun _ => 0) ordPlain
        (fun x => decide (x ≠ 0)) (fun _ _ _ x => decide (x ≠ 0)) y a).Ch e x) :=
  runO_erase _ _ _ _ _ _ _ _ _ 0 _ _ (fun x hx => by simp [hx]) (by decide) _ _ (fun _ _ _ => by decide)
    (fun _ _ _ x hx => rfl) y A (fun a _ => card_members_le_of_card _ (by simp) _)

/-- `mean_round` on an instance: one slot list `[1]`, two slots; the occupant's increment averages to its loss, and a
non-occupant's to `0`. -/
example (v : ℝ) : ∑ k : Fin 2, (1 / (2 : ℝ)) * (if [(1 : Fin 2)][(k : ℕ)]? = some 1 then (2 : ℝ) * v else 0) = v := by
  have := mean_round 2 [(1 : Fin 2)] (by simp) (by simp) 1 v
  simpa using this

example (v : ℝ) : ∑ k : Fin 2, (1 / (2 : ℝ)) * (if [(1 : Fin 2)][(k : ℕ)]? = some 0 then (2 : ℝ) * v else 0) = 0 := by
  have := mean_round 2 [(1 : Fin 2)] (by simp) (by simp) 0 v
  simpa using this

end Pool.P0088.Tests
