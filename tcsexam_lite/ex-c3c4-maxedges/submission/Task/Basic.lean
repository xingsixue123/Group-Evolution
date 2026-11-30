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

-- END OF FIXED PART

section

/-- The official claim `submission_lower` with its free numeral as the argument `pool_k` (the task lets you change only that numeral). A claim PR proves `Pool.Task.Lower <numeral>`. -/
def _root_.Pool.Task.Lower (pool_k : Nat) : Prop :=
  ∃ g : Gph 124, WellFormed 124 g = true ∧ C3C4Free 124 g = true ∧ edgeCount 124 g ≥ pool_k

end

-- ===== pool module Pool.P0004.Statement =====
section

namespace Pool.P0004

/-- The claimed statement: a WellFormed, C3C4Free graph on 124 vertices with at least 630 edges. -/
def MainStatement : Prop := Pool.Task.Lower 630

end Pool.P0004
end

-- ===== pool module Pool.P0004.Edges =====
section

namespace Pool.P0004

/-- Edge list (630 edges, vertices 0..123) of a girth-5 graph on 124 vertices.
Vertices 0..122 and edges among them: the 621-edge graph on 123 vertices on line 30 of
n123.g6 in resultGraphs/iter2DownXtra_150.zip of github.com/AGT-Kulak/searchMaxSizeMinGirth
(Goedgebeur–Jooken–Joret–Van den Eede, arXiv:2508.05562), in graph6 order.
Vertex 123 is new, adjacent to 2, 14, 15, 19, 21, 22, 45, 61, 86 (pairwise at distance >= 3 there). -/
def edges : List (Nat × Nat) := [
    (0, 26), (0, 38), (0, 60), (0, 64), (0, 78), (0, 101), (0, 108), (0, 116), (0, 117), (1, 42), (1, 56), (1, 66),
    (1, 80), (1, 82), (1, 83), (1, 86), (1, 102), (1, 108), (2, 37), (2, 54), (2, 60), (2, 81), (2, 84), (2, 95),
    (2, 105), (2, 111), (2, 115), (2, 123), (3, 44), (3, 53), (3, 61), (3, 70), (3, 100), (3, 105), (3, 112), (3, 113),
    (3, 114), (4, 29), (4, 49), (4, 55), (4, 73), (4, 79), (4, 97), (4, 98), (4, 110), (4, 115), (5, 52), (5, 62),
    (5, 72), (5, 77), (5, 80), (5, 81), (5, 113), (5, 116), (5, 118), (6, 51), (6, 71), (6, 75), (6, 83), (6, 87),
    (6, 106), (6, 111), (6, 120), (6, 122), (7, 54), (7, 68), (7, 71), (7, 78), (7, 86), (7, 94), (7, 107), (7, 110),
    (7, 119), (8, 31), (8, 58), (8, 61), (8, 72), (8, 76), (8, 82), (8, 96), (8, 115), (8, 122), (9, 50), (9, 59),
    (9, 74), (9, 84), (9, 86), (9, 91), (9, 93), (9, 109), (9, 120), (10, 32), (10, 40), (10, 85), (10, 99), (10, 103),
    (10, 106), (10, 118), (10, 119), (10, 121), (11, 41), (11, 45), (11, 58), (11, 63), (11, 65), (11, 77), (11, 78), (11, 85),
    (11, 120), (12, 22), (12, 39), (12, 48), (12, 57), (12, 67), (12, 97), (12, 113), (12, 119), (12, 122), (13, 22), (13, 63),
    (13, 80), (13, 92), (13, 100), (13, 104), (13, 111), (13, 117), (13, 121), (14, 20), (14, 47), (14, 53), (14, 55), (14, 59),
    (14, 65), (14, 82), (14, 101), (14, 118), (14, 123), (15, 18), (15, 35), (15, 51), (15, 98), (15, 99), (15, 102), (15, 109),
    (15, 112), (15, 116), (15, 123), (16, 21), (16, 28), (16, 57), (16, 69), (16, 79), (16, 81), (16, 83), (16, 85), (16, 112),
    (17, 19), (17, 30), (17, 56), (17, 67), (17, 77), (17, 84), (17, 87), (17, 90), (17, 103), (18, 43), (18, 46), (18, 52),
    (18, 68), (18, 69), (18, 76), (18, 87), (18, 121), (19, 27), (19, 33), (19, 66), (19, 70), (19, 74), (19, 110), (19, 121),
    (19, 122), (19, 123), (20, 62), (20, 75), (20, 79), (20, 96), (20, 107), (20, 109), (20, 114), (20, 117), (21, 34), (21, 36),
    (21, 64), (21, 73), (21, 104), (21, 114), (21, 119), (21, 120), (21, 123), (22, 49), (22, 50), (22, 76), (22, 89), (22, 106),
    (22, 107), (22, 108), (22, 123), (23, 44), (23, 47), (23, 48), (23, 72), (23, 85), (23, 86), (23, 87), (23, 89), (23, 95),
    (23, 117), (24, 25), (24, 45), (24, 46), (24, 48), (24, 73), (24, 74), (24, 75), (24, 105), (24, 108), (24, 118), (25, 43),
    (25, 47), (25, 50), (25, 70), (25, 71), (25, 103), (25, 104), (25, 115), (25, 116), (26, 31), (26, 62), (26, 65), (26, 67),
    (26, 69), (26, 86), (26, 98), (26, 104), (26, 105), (27, 34), (27, 39), (27, 52), (27, 63), (27, 71), (27, 79), (27, 82),
    (27, 89), (27, 105), (28, 32), (28, 33), (28, 58), (28, 68), (28, 90), (28, 97), (28, 102), (28, 105), (28, 117), (29, 33),
    (29, 36), (29, 39), (29, 46), (29, 77), (29, 86), (29, 96), (29, 101), (29, 111), (30, 41), (30, 44), (30, 46), (30, 49),
    (30, 54), (30, 57), (30, 82), (30, 104), (30, 109), (31, 33), (31, 43), (31, 45), (31, 54), (31, 59), (31, 89), (31, 99),
    (31, 114), (32, 45), (32, 52), (32, 56), (32, 95), (32, 101), (32, 104), (32, 107), (32, 122), (33, 44), (33, 50), (33, 51),
    (33, 92), (33, 94), (33, 118), (34, 37), (34, 46), (34, 51), (34, 58), (34, 67), (34, 80), (34, 88), (34, 107), (35, 78),
    (35, 83), (35, 84), (35, 88), (35, 89), (35, 96), (35, 97), (35, 104), (35, 118), (36, 42), (36, 60), (36, 65), (36, 89),
    (36, 90), (36, 109), (36, 113), (36, 121), (37, 38), (37, 48), (37, 50), (37, 65), (37, 96), (37, 99), (37, 100), (37, 110),
    (38, 39), (38, 45), (38, 68), (38, 72), (38, 83), (38, 92), (38, 103), (38, 109), (39, 40), (39, 43), (39, 53), (39, 95),
    (39, 102), (39, 120), (40, 44), (40, 69), (40, 75), (40, 78), (40, 80), (40, 90), (40, 93), (40, 115), (41, 62), (41, 74),
    (41, 89), (41, 100), (41, 101), (41, 102), (41, 115), (41, 119), (42, 67), (42, 74), (42, 76), (42, 78), (42, 79), (42, 92),
    (42, 95), (42, 99), (43, 55), (43, 66), (43, 84), (43, 85), (43, 100), (43, 107), (44, 65), (44, 73), (44, 91), (44, 107),
    (44, 116), (45, 79), (45, 87), (45, 88), (45, 91), (45, 113), (45, 123), (46, 59), (46, 61), (46, 81), (46, 106), (46, 117),
    (47, 54), (47, 69), (47, 77), (47, 88), (47, 92), (47, 102), (47, 122), (48, 93), (48, 94), (48, 98), (48, 101), (48, 114),
    (48, 121), (49, 58), (49, 66), (49, 69), (49, 71), (49, 95), (49, 114), (49, 118), (50, 62), (50, 78), (50, 82), (50, 87),
    (50, 112), (51, 55), (51, 93), (51, 95), (51, 103), (51, 108), (51, 113), (52, 57), (52, 65), (52, 92), (52, 108), (52, 114),
    (52, 115), (53, 58), (53, 81), (53, 87), (53, 94), (53, 99), (53, 104), (53, 108), (54, 97), (54, 108), (54, 112), (54, 120),
    (54, 121), (55, 56), (55, 57), (55, 72), (55, 78), (55, 91), (55, 105), (56, 61), (56, 69), (56, 89), (56, 94), (56, 116),
    (56, 120), (57, 60), (57, 70), (57, 86), (57, 88), (57, 99), (58, 75), (58, 86), (58, 116), (58, 121), (59, 63), (59, 83),
    (59, 90), (59, 95), (59, 110), (59, 116), (60, 63), (60, 87), (60, 93), (60, 102), (60, 107), (60, 118), (61, 62), (61, 71),
    (61, 85), (61, 92), (61, 93), (61, 97), (61, 123), (62, 73), (62, 88), (62, 95), (62, 121), (63, 73), (63, 94), (63, 96),
    (63, 103), (63, 112), (64, 75), (64, 77), (64, 82), (64, 91), (64, 94), (64, 95), (64, 97), (64, 100), (65, 66), (65, 97),
    (65, 106), (66, 88), (66, 93), (66, 112), (66, 117), (66, 119), (67, 68), (67, 91), (67, 112), (67, 115), (67, 118), (68, 70),
    (68, 73), (68, 89), (68, 93), (68, 111), (69, 74), (69, 96), (69, 113), (70, 80), (70, 95), (70, 96), (70, 98), (70, 106),
    (71, 90), (71, 91), (71, 99), (71, 101), (72, 74), (72, 90), (72, 104), (72, 106), (72, 112), (73, 84), (73, 99), (73, 122),
    (74, 97), (74, 107), (74, 111), (75, 89), (75, 92), (75, 110), (75, 112), (76, 88), (76, 101), (76, 103), (76, 105), (76, 110),
    (76, 120), (77, 83), (77, 93), (77, 99), (77, 105), (78, 114), (78, 122), (79, 93), (79, 100), (79, 106), (79, 116), (80, 87),
    (80, 97), (80, 101), (80, 109), (81, 89), (81, 91), (81, 98), (81, 103), (81, 122), (82, 98), (82, 111), (82, 113), (83, 107),
    (83, 115), (83, 121), (84, 92), (84, 101), (84, 106), (84, 113), (85, 108), (85, 109), (85, 110), (85, 111), (86, 100), (86, 103),
    (86, 123), (87, 119), (88, 90), (88, 94), (88, 111), (90, 98), (90, 100), (90, 108), (91, 96), (91, 102), (91, 121), (92, 98),
    (92, 119), (93, 104), (94, 106), (94, 109), (94, 115), (96, 108), (96, 119), (97, 103), (98, 107), (98, 120), (99, 117), (100, 118),
    (100, 122), (101, 112), (102, 106), (102, 110), (102, 114), (103, 114), (104, 110), (105, 109), (105, 119), (109, 122), (110, 113), (111, 114),
    (111, 116), (113, 117), (115, 117), (116, 119), (117, 120), (118, 120)]

end Pool.P0004
end

-- ===== pool module Pool.P0004.Main =====
section

namespace Pool.P0004

open ExC3C4

/-- `ex(124, {C3, C4}) ≥ 630`: the graph `ofEdges 124 edges` is well formed, has no triangle and
no 4-cycle, and has at least 630 edges (all three checks by `native_decide`). -/
theorem lower_630 : Pool.Task.Lower 630 :=
  ⟨ofEdges 124 edges, by native_decide, by native_decide, by native_decide⟩

end Pool.P0004
end


/- Your work goes below. Prove the claim.

Rules (machine-checked):
- You may change only the numeral `m` at the end of the claim statement;
  every other token of the claim lines (including the three `124`s) must
  remain exactly as written, and the claim body must stay between its
  `-- CLAIM submission_lower BEGIN/END` markers.
- No `sorry` / `admit` outside the claim body (a claim whose body still
  contains one simply does not score), no `axiom` / `sorryAx`, and the
  fixed part above must stay verbatim. `native_decide` is allowed (the
  judge whitelists `Lean.ofReduceBool` and `Lean.trustCompiler`).
- Auxiliary definitions between the fixed part and the claim (or after it)
  are free. Do not close `namespace ExC3C4`.
- Representation hint: bring your graph as an edge list
  `def myEdges : List (Nat × Nat) := [(u₁, v₁), ...]` and prove the claim
  by `exact ⟨ofEdges 124 myEdges, by native_decide, by native_decide, by
  native_decide⟩`. At the record region (m ≈ 630) the native evaluation
  takes seconds. -/

/-- Lower-bound (construction) claim: there exists a graph on 124 vertices
with no `C3` and no `C4` and at least `m` edges, certifying
`ex(124, {C3,C4}) ≥ m`. `m = 629` ties the published record (Goedgebeur,
Jooken, Joret, Van den Eede 2025); `m = 630` is a literature-level new
result. Pick your `m`. -/
theorem submission_lower : ∃ g : Gph 124, WellFormed 124 g = true ∧ C3C4Free 124 g = true ∧ edgeCount 124 g ≥ 630 := by
-- CLAIM submission_lower BEGIN
  exact Pool.P0004.lower_630
-- CLAIM submission_lower END

end ExC3C4
