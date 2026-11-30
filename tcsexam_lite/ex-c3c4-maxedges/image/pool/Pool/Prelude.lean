/- Pool prelude, generated from the task statement (Task/Basic.lean, sha256 5404bed7dff9aadf509d8e059231997a64af396375335cefd76db09c51392480).
   Do not edit: owned by the harness.
   Below: the task's fixed part verbatim, then the official slots as propositions `Pool.Task.Lower`. -/
set_option autoImplicit true
set_option relaxedAutoImplicit true  -- the official grader's defaults (added by make_task_prelude.py)
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option synthInstance.maxSize 512

/-!
# ex(n, {C3, C4}): edge-maximal graphs with no triangle and no 4-cycle

Fixed definition layer for the task `ex-c3c4-maxedges-lean-open`. Everything
from the top of this file down to the line `-- END OF FIXED PART` is part of
the problem statement. The judge checks it verbatim; do not edit, move, or
delete it. Your work (auxiliary definitions, the witness edge list, and the
proof of the claim) goes below the mark.

The extremal function `ex(n, {C3, C4})` is the largest number of edges in a
graph on `n` vertices with **no triangle (`C3`) and no 4-cycle (`C4`)** —
equivalently, with girth (shortest cycle length) at least 5. The function is
known exactly only up to `n = 53` (Afzaly–McKay data page,
<https://users.cecs.anu.edu.au/~bdm/data/extremal.html>); for every `n ≥ 54`
only construction records exist, with no upper-bound proofs. The standing
records were computed by J. Goedgebeur, J. Jooken, G. Joret and
J. Van den Eede (2025, [arXiv:2508.05562](https://arxiv.org/abs/2508.05562);
to appear in Experimental Mathematics) with roughly 380 CPU-days of local
search, and are published in machine-readable form at
<https://github.com/AGT-Kulak/searchMaxSizeMinGirth>.

On the main order of this task, `n = 124`, the published record is **629
edges**. A certified graph with 630 edges or more is a literature-level new
result: it improves the best known lower bound on `ex(124, {C3,C4})`.
-/

namespace ExC3C4

/-- A graph on `n` vertices given by an adjacency function. Values outside
`{0, ..., n-1}²` are don't-care: every predicate below only inspects
vertices `< n`. Data only; well-formedness is a checked predicate. -/
structure Gph (n : Nat) where
  adj : Nat → Nat → Bool

/-- Adjacency matrix built from an edge list (symmetric closure, loops kept
as listed so that `WellFormed` can reject them). -/
def ofEdges (n : Nat) (es : List (Nat × Nat)) : Gph n :=
  let mat := Id.run do
    let mut a := Array.replicate n (Array.replicate n false)
    for e in es do
      if e.1 < n && e.2 < n then
        a := a.set! e.1 ((a[e.1]!).set! e.2 true)
        a := a.set! e.2 ((a[e.2]!).set! e.1 true)
    return a
  ⟨fun i j => mat[i]![j]!⟩

/-- `WellFormed n g`: the adjacency function is symmetric and loopless on the
relevant range. Matches the solver sibling's format checks (an edge list is
always symmetric by construction of `ofEdges`; a listed self-loop `(i, i)`
sets `adj i i = true` and is rejected here). -/
def WellFormed (n : Nat) (g : Gph n) : Bool :=
  (List.range n).all fun i => (List.range n).all fun j =>
    (g.adj i j == g.adj j i) && (!(i == j) || !(g.adj i j))

/-- `edgeCount n g`: the number of edges, counted as pairs `i < j`. Matches
the solver sibling's edge count exactly (its checker stores each listed pair
once in both directions and counts `|E|`; here the `i < j` count of a
symmetric loopless adjacency is the same number). -/
def edgeCount (n : Nat) (g : Gph n) : Nat :=
  (List.range n).foldl (fun acc i =>
    (List.range n).foldl (fun acc2 j =>
      if i < j && g.adj i j then acc2 + 1 else acc2) acc) 0

/-- `NoC3 n g`: no triangle — for every triple `(i, j, k)`, the three
adjacencies are not all true. This is the solver checker's "for every edge
`(u,v)`, the neighbourhoods of `u` and `v` are disjoint", quantified over
triples instead: a triangle is exactly an edge plus a common neighbour. -/
def NoC3 (n : Nat) (g : Gph n) : Bool :=
  (List.range n).all fun i => (List.range n).all fun j => (List.range n).all fun k =>
    !(g.adj i j && g.adj j k && g.adj i k)

/-- `NoC4 n g`: no 4-cycle — any two distinct vertices have **at most one
common neighbour**. Two distinct length-2 paths between the same pair of
vertices are exactly a 4-cycle, so this counting formulation is the same
constraint as the solver checker's two-path scan, with no notion of path or
cycle needed. (The diagonal `i = j` is excluded: a length-2 path from a
vertex back to itself is not a 4-cycle.) -/
def NoC4 (n : Nat) (g : Gph n) : Bool :=
  (List.range n).all fun i => (List.range n).all fun j =>
    i == j || (((List.range n).filter fun k => g.adj i k && g.adj j k).length ≤ 1)

/-- `C3C4Free n g`: girth at least 5 — no `C3` and no `C4`. -/
def C3C4Free (n : Nat) (g : Gph n) : Bool := NoC3 n g && NoC4 n g


section

/-- The official claim `submission_lower` with its free numeral as the argument `pool_k` (the task lets you change only that numeral). A claim PR proves `Pool.Task.Lower <numeral>`. -/
def _root_.Pool.Task.Lower (pool_k : Nat) : Prop :=
  ∃ g : Gph 124, WellFormed 124 g = true ∧ C3C4Free 124 g = true ∧ edgeCount 124 g ≥ pool_k

end

end ExC3C4
