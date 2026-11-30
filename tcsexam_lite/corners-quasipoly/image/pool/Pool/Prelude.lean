/- Pool prelude, generated from the task statement (Task/Basic.lean, sha256 dbd1c21ed5d42b2ec6dded386523adf5c56a0250f1db6c23629de70e3d924b41).
   Do not edit: owned by the harness.
   Below: the task's fixed part verbatim, then the official slots as propositions `Pool.Task.Main`. -/
/-
Self-contained statement layer for a theorem in additive combinatorics:
a quasipolynomial upper bound for corner-free sets.

The fixed part (everything above the end-of-fixed-part marker line) is the
definition layer the main theorem's statement needs: the corner-free
predicate on a finite abelian group. Fidelity notes live in
`tests/reference/`.
-/


import Mathlib
set_option autoImplicit true
set_option relaxedAutoImplicit true  -- the official grader's defaults (added by make_task_prelude.py)

namespace CornersQuasipoly

/-! ## The corner-free predicate -/

/-- `A ⊆ G × G` is corner-free: there are no `x, y, d ∈ G` with `d ≠ 0` such
that `(x, y), (x + d, y), (x, y + d) ∈ A` (the hypothesis of the main theorem). -/
def CornerFree {G : Type*} [AddCommGroup G] (A : Finset (G × G)) : Prop :=
 ∀ x y d : G, d ≠ 0 → (x, y) ∈ A → (x + d, y) ∈ A → (x, y + d) ∉ A


section

/-- The statement of the official slot `corners_quasipoly_bound`, verbatim (with the section variables it uses and its hypotheses as `∀` binders). A claim PR proves this proposition. -/
def _root_.Pool.Task.Main : Prop :=
  ∃ c : ℝ, 0 < c ∧
 ∀ G : Type, ∀ [Fintype G] [AddCommGroup G] [DecidableEq G],
 ∀ A : Finset (G × G), CornerFree A →
 (A.card : ℝ) ≤ (Fintype.card G : ℝ) ^ 2 *
 Real.exp (-c * (Real.log (Fintype.card G)) ^ (1 / 600 : ℝ))

end

end CornersQuasipoly
