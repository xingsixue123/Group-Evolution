set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-!
# Kissing number in dimension 13: integer kissing configurations in Z^13

Fixed definition layer for the task `kissing-d13-lean-open`. Everything from
the top of this file down to the line `-- END OF FIXED PART` is part of the
problem statement. The judge checks it verbatim; do not edit, move, or
delete it. Your work (auxiliary definitions, lemmas, the point list, and
the proof of the claim) goes below the mark.

The **kissing number** in dimension 13 is the largest number of unit spheres
that can simultaneously touch a central unit sphere in `R^13` without
overlapping one another; equivalently, the largest number of points that
can be placed on the unit sphere `S^12` with every pair separated by an
angle of at least 60°. The published interval is

    1154 <= kissing number <= 2064

(lower bound: V. A. Zinoviev & T. Ericson, *New lower bounds for contact
numbers in small dimensions*, Problemy Peredachi Informatsii 35 (1999),
3–11; English translation in Problems of Information Transmission 35
(1999), 287–294 — unimproved for 27 years: while AI search moved the
dimension-11 lower bound twice in 15 months, dimension 13 has seen no
progress since 1999; upper bound: D. de Laat & N. Leijenhorst, *Solving
clustered low-rank semidefinite programs arising from polynomial
optimization*, Mathematical Programming Computation 16 (2024), 503–534).
A valid configuration of `n` points certifies `kissing number >= n`;
`n = 1154` ties the standing record, and `n >= 1155` is a
literature-level new result.
-/

namespace KD13

/-- `normSq x` is the squared Euclidean norm `‖x‖²` of an integer vector in
`Z^13`: the sum of the squares of its thirteen coordinates, in exact integer
arithmetic (no floating point anywhere). -/
def normSq (x : Fin 13 → Int) : Int :=
  (List.finRange 13).foldl (fun s i => s + x i * x i) 0

/-- `distSq x y` is the squared Euclidean distance `‖x − y‖²` between two
integer vectors in `Z^13`, in exact integer arithmetic. -/
def distSq (x y : Fin 13 → Int) : Int :=
  (List.finRange 13).foldl (fun s i => s + (x i - y i) * (x i - y i)) 0

/-- `isKissingConfig S` is the computable predicate "the list `S` of integer
vectors in `Z^13` forms a valid kissing configuration":

1. `S` is nonempty;
2. every point of `S` is nonzero;
3. for every pair of positions `i ≠ j` in `S`,
   `M ≤ ‖x_i − x_j‖²`, where `M = max_z ‖z‖²` is the largest squared norm
   in `S` — i.e. `max ‖x‖² ≤ min ‖x − y‖²` over distinct points.

This matches the checker of the solver sibling task `kissing-d13` clause by
clause:

- the **zero vector** is rejected by clause 2 (the radial-projection
  argument needs nonzero vectors), exactly as the checker rejects it;
- **duplicate points** need no clause of their own: two positions carrying
  the same (nonzero) point give `‖x_i − x_j‖² = 0 < M`, so clause 3
  already rejects every list with duplicates, exactly as the checker
  rejects them;
- clause 3 quantifies over **positions** (via `List.zipIdx`), so the
  diagonal cases `i = j` (where the inequality would read `M ≤ 0`) are
  excluded, while every pair of distinct positions is checked — the
  checker's `‖x − y‖² < max_z ‖z‖²` rejection, read contrapositively.

All clauses live inside a single computable `Bool` function, so `decide` /
`native_decide` check concrete configurations directly and no per-clause
`Decidable` instance synthesis is involved.

A computable `isKissingConfig S = true` (packaged as `KissingConfig S`)
together with `n ≤ S.length` is a machine-checkable certificate that the
13-dimensional kissing number is at least `S.length`, hence at least `n`.
Write `M = max ‖x‖²` and `m = min ‖x − y‖²`, so `M ≤ m`, and rescale all
points by `1/sqrt(m)`: then every pairwise distance is `≥ 1` and every
norm is `≤ 1`. For two points with `a = ‖x‖ ≤ b = ‖y‖ ≤ 1`,

    cos(angle(x,y)) = (a² + b² − ‖x−y‖²) / (2ab)
                    ≤ (a² + b² − 1) / (2ab) ≤ 1/2,

where the last step uses `a² − ab + b² = b² − a(b − a) ≤ b² ≤ 1`. So every
pairwise angle is at least 60°, and projecting the `S.length` nonzero
points radially onto the unit sphere (they are nonzero, so the projection
is defined) places `S.length` non-overlapping unit spheres around a
central one. -/
def isKissingConfig (S : List (Fin 13 → Int)) : Bool :=
  let M := S.foldl (fun m x => if m < normSq x then normSq x else m) 0
  decide (0 < S.length) &&
    S.all (fun x => normSq x != 0) &&
    S.zipIdx.all fun (x, i) =>
      S.zipIdx.all fun (y, j) =>
        i == j || decide (M ≤ distSq x y)

/-- `KissingConfig S` packages the computable predicate as the proposition
`isKissingConfig S = true`.

Marked `@[reducible]` so that decidable instances for concrete point lists
are found by typeclass resolution (e.g. `by native_decide` can check
configurations directly). -/
@[reducible]
def KissingConfig (S : List (Fin 13 → Int)) : Prop := isKissingConfig S = true

-- END OF FIXED PART

section

/-- The official claim `submission_lower` with its free numeral as the argument `pool_k` (the task lets you change only that numeral). A claim PR proves `Pool.Task.Lower <numeral>`. -/
def _root_.Pool.Task.Lower (pool_k : Nat) : Prop :=
  ∃ S : List (Fin 13 → Int), S.length ≥ pool_k ∧ KissingConfig S

end

-- ===== pool module Pool.P0001.Main =====
section

/-!
# A 1154-point kissing configuration in `Z^13`

Integer version of the Zinoviev–Ericson (1999) construction, scaled by `t = 9`
(every point has squared norm `1296`):

* `blockPts` (816 points): `18 * (±1)` on the four coordinates of each block of `c1`,
  a binary constant-weight code of length 12, weight 4 and minimum distance 4 with 51 words;
  last coordinate `0`.
* `codePts` (288 points): `(9 * (-1)^a_i)_i` for each word `a` of the length-12 binary code
  `a2` (144 words, minimum distance 4: the 132 hexads of the Steiner system `S(5,6,12)`,
  6 disjoint pairs and their 6 complements), last coordinate `±18`.
* `axisPts` (48 points): `±(31,3,1,1)` placed cyclically at coordinates `i, i+1, i+2, i+3`
  (mod 12), last coordinate `±18`. This integer vector (squared norm `972 = 12 * 81`) replaces
  the irrational `2 * sqrt 3 * 9 * e_i` of the original construction.
* `polePts` (2 points): `(0, …, 0, ±36)`.
-/

namespace Pool.P0001

/-- A point of `Z^13` from its list of coordinates (missing coordinates are `0`). -/
def pt (v : List Int) : Fin 13 → Int := fun k => v.getD k.val 0

/-- 51 blocks of size 4 in `{0,…,11}`, pairwise meeting in at most 2 points. -/
def c1 : List (List Nat) := [
  [0, 1, 2, 5],
  [0, 1, 3, 11],
  [0, 1, 4, 7],
  [0, 1, 6, 9],
  [0, 1, 8, 10],
  [0, 2, 3, 6],
  [0, 2, 4, 11],
  [0, 2, 7, 9],
  [0, 3, 4, 9],
  [0, 3, 5, 10],
  [0, 3, 7, 8],
  [0, 4, 5, 8],
  [0, 4, 6, 10],
  [0, 5, 6, 7],
  [0, 5, 9, 11],
  [0, 6, 8, 11],
  [0, 7, 10, 11],
  [1, 2, 3, 7],
  [1, 2, 4, 10],
  [1, 2, 6, 8],
  [1, 2, 9, 11],
  [1, 3, 5, 8],
  [1, 3, 9, 10],
  [1, 4, 6, 11],
  [1, 4, 8, 9],
  [1, 5, 7, 9],
  [1, 5, 10, 11],
  [1, 6, 7, 10],
  [1, 7, 8, 11],
  [2, 3, 4, 8],
  [2, 3, 5, 9],
  [2, 3, 10, 11],
  [2, 4, 5, 7],
  [2, 4, 6, 9],
  [2, 5, 6, 10],
  [2, 5, 8, 11],
  [2, 6, 7, 11],
  [2, 8, 9, 10],
  [3, 4, 5, 6],
  [3, 4, 7, 10],
  [3, 5, 7, 11],
  [3, 6, 7, 9],
  [3, 6, 8, 10],
  [3, 8, 9, 11],
  [4, 5, 9, 10],
  [4, 6, 7, 8],
  [4, 7, 9, 11],
  [4, 8, 10, 11],
  [5, 6, 8, 9],
  [5, 7, 8, 10],
  [6, 9, 10, 11]]

/-- The 132 hexads of the Steiner system `S(5,6,12)` (orbit of `{1,3,4,5,9,∞=11}` under `PSL(2,11)`). -/
def hexads : List (List Nat) := [
  [0, 1, 2, 3, 4, 9],
  [0, 1, 2, 3, 5, 11],
  [0, 1, 2, 3, 6, 7],
  [0, 1, 2, 3, 8, 10],
  [0, 1, 2, 4, 5, 7],
  [0, 1, 2, 4, 6, 8],
  [0, 1, 2, 4, 10, 11],
  [0, 1, 2, 5, 6, 10],
  [0, 1, 2, 5, 8, 9],
  [0, 1, 2, 6, 9, 11],
  [0, 1, 2, 7, 8, 11],
  [0, 1, 2, 7, 9, 10],
  [0, 1, 3, 4, 5, 8],
  [0, 1, 3, 4, 6, 10],
  [0, 1, 3, 4, 7, 11],
  [0, 1, 3, 5, 6, 9],
  [0, 1, 3, 5, 7, 10],
  [0, 1, 3, 6, 8, 11],
  [0, 1, 3, 7, 8, 9],
  [0, 1, 3, 9, 10, 11],
  [0, 1, 4, 5, 6, 11],
  [0, 1, 4, 5, 9, 10],
  [0, 1, 4, 6, 7, 9],
  [0, 1, 4, 7, 8, 10],
  [0, 1, 4, 8, 9, 11],
  [0, 1, 5, 6, 7, 8],
  [0, 1, 5, 7, 9, 11],
  [0, 1, 5, 8, 10, 11],
  [0, 1, 6, 7, 10, 11],
  [0, 1, 6, 8, 9, 10],
  [0, 2, 3, 4, 5, 6],
  [0, 2, 3, 4, 7, 10],
  [0, 2, 3, 4, 8, 11],
  [0, 2, 3, 5, 7, 8],
  [0, 2, 3, 5, 9, 10],
  [0, 2, 3, 6, 8, 9],
  [0, 2, 3, 6, 10, 11],
  [0, 2, 3, 7, 9, 11],
  [0, 2, 4, 5, 8, 10],
  [0, 2, 4, 5, 9, 11],
  [0, 2, 4, 6, 7, 11],
  [0, 2, 4, 6, 9, 10],
  [0, 2, 4, 7, 8, 9],
  [0, 2, 5, 6, 7, 9],
  [0, 2, 5, 6, 8, 11],
  [0, 2, 5, 7, 10, 11],
  [0, 2, 6, 7, 8, 10],
  [0, 2, 8, 9, 10, 11],
  [0, 3, 4, 5, 7, 9],
  [0, 3, 4, 5, 10, 11],
  [0, 3, 4, 6, 7, 8],
  [0, 3, 4, 6, 9, 11],
  [0, 3, 4, 8, 9, 10],
  [0, 3, 5, 6, 7, 11],
  [0, 3, 5, 6, 8, 10],
  [0, 3, 5, 8, 9, 11],
  [0, 3, 6, 7, 9, 10],
  [0, 3, 7, 8, 10, 11],
  [0, 4, 5, 6, 7, 10],
  [0, 4, 5, 6, 8, 9],
  [0, 4, 5, 7, 8, 11],
  [0, 4, 6, 8, 10, 11],
  [0, 4, 7, 9, 10, 11],
  [0, 5, 6, 9, 10, 11],
  [0, 5, 7, 8, 9, 10],
  [0, 6, 7, 8, 9, 11],
  [1, 2, 3, 4, 5, 10],
  [1, 2, 3, 4, 6, 11],
  [1, 2, 3, 4, 7, 8],
  [1, 2, 3, 5, 6, 8],
  [1, 2, 3, 5, 7, 9],
  [1, 2, 3, 6, 9, 10],
  [1, 2, 3, 7, 10, 11],
  [1, 2, 3, 8, 9, 11],
  [1, 2, 4, 5, 6, 9],
  [1, 2, 4, 5, 8, 11],
  [1, 2, 4, 6, 7, 10],
  [1, 2, 4, 7, 9, 11],
  [1, 2, 4, 8, 9, 10],
  [1, 2, 5, 6, 7, 11],
  [1, 2, 5, 7, 8, 10],
  [1, 2, 5, 9, 10, 11],
  [1, 2, 6, 7, 8, 9],
  [1, 2, 6, 8, 10, 11],
  [1, 3, 4, 5, 6, 7],
  [1, 3, 4, 5, 9, 11],
  [1, 3, 4, 6, 8, 9],
  [1, 3, 4, 7, 9, 10],
  [1, 3, 4, 8, 10, 11],
  [1, 3, 5, 6, 10, 11],
  [1, 3, 5, 7, 8, 11],
  [1, 3, 5, 8, 9, 10],
  [1, 3, 6, 7, 8, 10],
  [1, 3, 6, 7, 9, 11],
  [1, 4, 5, 6, 8, 10],
  [1, 4, 5, 7, 8, 9],
  [1, 4, 5, 7, 10, 11],
  [1, 4, 6, 7, 8, 11],
  [1, 4, 6, 9, 10, 11],
  [1, 5, 6, 7, 9, 10],
  [1, 5, 6, 8, 9, 11],
  [1, 7, 8, 9, 10, 11],
  [2, 3, 4, 5, 7, 11],
  [2, 3, 4, 5, 8, 9],
  [2, 3, 4, 6, 7, 9],
  [2, 3, 4, 6, 8, 10],
  [2, 3, 4, 9, 10, 11],
  [2, 3, 5, 6, 7, 10],
  [2, 3, 5, 6, 9, 11],
  [2, 3, 5, 8, 10, 11],
  [2, 3, 6, 7, 8, 11],
  [2, 3, 7, 8, 9, 10],
  [2, 4, 5, 6, 7, 8],
  [2, 4, 5, 6, 10, 11],
  [2, 4, 5, 7, 9, 10],
  [2, 4, 6, 8, 9, 11],
  [2, 4, 7, 8, 10, 11],
  [2, 5, 6, 8, 9, 10],
  [2, 5, 7, 8, 9, 11],
  [2, 6, 7, 9, 10, 11],
  [3, 4, 5, 6, 8, 11],
  [3, 4, 5, 6, 9, 10],
  [3, 4, 5, 7, 8, 10],
  [3, 4, 6, 7, 10, 11],
  [3, 4, 7, 8, 9, 11],
  [3, 5, 6, 7, 8, 9],
  [3, 5, 7, 9, 10, 11],
  [3, 6, 8, 9, 10, 11],
  [4, 5, 6, 7, 9, 11],
  [4, 5, 8, 9, 10, 11],
  [4, 6, 7, 8, 9, 10],
  [5, 6, 7, 8, 10, 11]]

/-- The supports of the 144 words of the binary code `a2`. -/
def a2 : List (List Nat) :=
  hexads ++ ((List.range 6).map fun i => [2 * i, 2 * i + 1]) ++
    ((List.range 6).map fun i => (List.range 12).filter fun j => j != 2 * i && j != 2 * i + 1)

/-- All sign lists of length `n`. -/
def signs : Nat → List (List Int)
  | 0 => [[]]
  | n + 1 => (signs n).flatMap fun s => [1 :: s, -1 :: s]

/-- Coordinates of the vector with value `c j` at coordinate `S[j]`, as a list of length 13. -/
def place (S : List Nat) (c : List Int) (h : Int) : List Int :=
  ((List.range 12).map fun i =>
    match S.idxOf? i with
    | some j => c.getD j 0
    | none => 0) ++ [h]

def blockPts : List (List Int) :=
  c1.flatMap fun S => (signs 4).map fun s => place S (s.map (18 * ·)) 0

def codePts : List (List Int) :=
  a2.flatMap fun a => [18, -18].map fun h =>
    ((List.range 12).map fun i => if a.contains i then (-9 : Int) else 9) ++ [h]

def axisPts : List (List Int) :=
  (List.range 12).flatMap fun i => [1, -1].flatMap fun (e : Int) => [18, -18].map fun h =>
    place ((List.range 4).map fun k => (i + k) % 12) ([31, 3, 1, 1].map (e * ·)) h

def polePts : List (List Int) := [place [] [] 36, place [] [] (-36)]

/-- The 1154 points. -/
def points : List (Fin 13 → Int) :=
  (blockPts ++ codePts ++ axisPts ++ polePts).map pt

theorem points_length : points.length = 1154 := by native_decide

theorem points_kissing : KD13.KissingConfig points := by native_decide

theorem lower_main : Pool.Task.Lower 1154 :=
  ⟨points, by rw [points_length]; exact Nat.le_refl _, points_kissing⟩

end Pool.P0001
end

-- ===== pool module Pool.P0001.Statement =====
section

/-!
# Main statement

`Pool.Task.Lower 1154`: there is a list of at least 1154 integer vectors in `Z^13` satisfying the
task's `KissingConfig` predicate (ties the Zinoviev–Ericson 1999 record).
-/

namespace Pool.P0001

theorem lower_1154 : Pool.Task.Lower 1154 := lower_main

end Pool.P0001
end


/- Your work goes below. Prove the claim.

Rules (machine-checked):
- You may change only the numeral `n` in the claim statement; every other
  token of the claim lines must remain exactly as written, and the claim
  body must stay between its `-- CLAIM submission_lower BEGIN/END` markers.
- No `sorry` / `admit` outside the claim body (a claim whose body still
  contains one simply does not score), no `axiom` / `sorryAx`, and the
  fixed part above must stay verbatim. `native_decide` is allowed (the
  judge whitelists `Lean.ofReduceBool` and `Lean.trustCompiler`).
- Auxiliary definitions and lemmas between the fixed part and the claim
  (or after it) are free. Do not close `namespace KD13`.
- Representation hint: the record region is `n ≈ 1154`, where the judge
  scans ~1.3M ordered point pairs at thirteen integer operations each —
  any `List` of points works. Write points through a small helper, e.g.
  `def pt (v : List Int) : Fin 13 → Int := fun k => v.getD k.val 0`, or
  generate the list programmatically. -/

theorem submission_lower : ∃ S : List (Fin 13 → Int), S.length ≥ 1154 ∧ KissingConfig S := by
-- CLAIM submission_lower BEGIN
  exact Pool.P0001.lower_1154
-- CLAIM submission_lower END

end KD13
