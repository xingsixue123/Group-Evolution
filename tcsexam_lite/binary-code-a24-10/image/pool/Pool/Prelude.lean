/- Pool prelude, generated from the task statement (Task/Basic.lean, sha256 f17e8a88974a1128fa9fa4a738ea7aa1b4516b2a7d2ef40b41572ab881d309d9).
   Do not edit: owned by the harness.
   Below: the task's fixed part verbatim, then the official slots as propositions `Pool.Task.Construction`, `Pool.Task.Upper`. -/
import Mathlib
set_option autoImplicit true
set_option relaxedAutoImplicit true  -- the official grader's defaults (added by make_task_prelude.py)

/-!
# Binary error-correcting codes of length 24 and minimum distance 10 — fixed definition layer

A **binary error-correcting code** of length 24 and minimum Hamming
distance 10 is a set `S` of 24-bit words such that every two distinct
codewords differ in at least 10 coordinates. The largest possible size is
`A(24,10)`, known only to lie in `136 ≤ A(24,10) ≤ 268` (see
`instruction.md` for references).

Words are functions `Fin 24 → Fin 2`; `hammingDist x y` (mathlib) counts
the coordinates on which `x` and `y` differ. `MinDist10 S` below says the
code `S` has minimum distance at least 10.

Everything from the top of this file down to the line
`-- END OF FIXED PART` is part of the problem statement. The judge checks
it verbatim; do not edit, move, or delete it. Your work (auxiliary
definitions, lemmas, the codeword table, and the proofs of the claims)
goes below the mark.
-/

/-- `MinDist10 S` says that `S ⊆ {0,1}^24` is a **binary code of length 24
and minimum distance 10**: any two distinct codewords `x y ∈ S` differ in
at least 10 coordinates (`10 ≤ hammingDist x y`).

A proof of `MinDist10 S` together with `m ≤ S.card` certifies
`A(24,10) ≥ m`; a proof that every `S` with `MinDist10 S` has
`S.card ≤ k` certifies `A(24,10) ≤ k`.

Marked `@[reducible]` so that decidable instances for concrete codes are
found by typeclass resolution (`by native_decide` can check concrete
codes directly). -/
@[reducible]
def MinDist10 (S : Finset (Fin 24 → Fin 2)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 10 ≤ hammingDist x y


section

/-- The official claim `submission_construction` with its free numeral as the argument `pool_k` (the task lets you change only that numeral). A claim PR proves `Pool.Task.Construction <numeral>`. -/
def _root_.Pool.Task.Construction (pool_k : Nat) : Prop :=
  ∃ S : Finset (Fin 24 → Fin 2), MinDist10 S ∧ pool_k ≤ S.card

end

section

/-- The official claim `submission_upper` with its free numeral as the argument `pool_k` (the task lets you change only that numeral). A claim PR proves `Pool.Task.Upper <numeral>`. -/
def _root_.Pool.Task.Upper (pool_k : Nat) : Prop :=
  ∀ S : Finset (Fin 24 → Fin 2), MinDist10 S → S.card ≤ pool_k

end

