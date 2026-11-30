import Mathlib

set_option maxRecDepth 100000
set_option maxHeartbeats 0

-- Instance synthesis for `MonoFree` on a concrete coloring needs more
-- than the default `synthInstance.maxSize` (128): the two color clauses
-- double the instance tree. 512 gives comfortable headroom so that
-- `decide` / `native_decide` work on `MonoFree c` directly.
set_option synthInstance.maxSize 512

/-!
# R(4,6): 2-colorings of K_N with no red K4 and no blue K6

Fixed definition layer for the task `ramsey-r46-lean`. Everything from
the top of this file down to the line `-- END OF FIXED PART` is part of
the problem statement. The judge checks it verbatim; do not edit, move,
or delete it. Your work (auxiliary definitions, lemmas, and the proofs
of the claims) goes below the mark.
-/

namespace R46

/-- A red/blue coloring of the edges of the complete graph `K_N` on the
vertex set `Fin N`: `c.color i j` is the color of the edge `{i, j}`,
where `0 = red` and `1 = blue` (the two elements of `Fin 2`).

The field `symm` forces the coloring to be symmetric: an edge is an
unordered pair, so `color i j` must agree with `color j i`.

The diagonal `color i i` is a don't-care value: `K_N` has no self-loops,
and `MonoFree` below only ever inspects pairs of distinct vertices, so
the diagonal can carry no mathematical content. -/
structure Coloring (N : ℕ) where
  color : Fin N → Fin N → Fin 2
  symm : ∀ i j, color i j = color j i

/-- `MonoFree c` says the coloring `c` has **no red `K4` and no blue
`K6`**: for every set `s` of vertices,

- if `s` has 4 elements, not all six of its internal edges are red
  (color `0`), and
- if `s` has 6 elements, not all fifteen of its internal edges are
  blue (color `1`).

This is the negated Ramsey property for `R(4,6)`. A coloring
`c : Coloring N` with `MonoFree c` certifies `R(4,6) > N`, i.e.
`R(4,6) ≥ N + 1`; a proof that no `c : Coloring N` is `MonoFree`
certifies `R(4,6) ≤ N`.

Reading the red edges as a graph `G` and the blue edges as its
complement, the first clause says that `G` is `K4`-free and the second
that `G` has no independent set of size 6 — the graph formulation used
by the solver sibling task `ramsey-r46`; the two formulations are
equivalent by unfolding the definitions.

Marked `@[reducible]` so that decidable instances for concrete
colorings are found by typeclass resolution (e.g. `by decide` or
`by native_decide` can check small colorings directly). -/
@[reducible]
def MonoFree {N : ℕ} (c : Coloring N) : Prop :=
  ∀ s : Finset (Fin N), (s.card = 4 →
    ¬ ∀ i ∈ s, ∀ j ∈ s, i ≠ j → c.color i j = 0) ∧
  (s.card = 6 →
    ¬ ∀ i ∈ s, ∀ j ∈ s, i ≠ j → c.color i j = 1)

-- END OF FIXED PART

section

/-- The official claim `submission_lower` with its free numeral as the argument `pool_k` (the task lets you change only that numeral). A claim PR proves `Pool.Task.Lower <numeral>`. -/
def _root_.Pool.Task.Lower (pool_k : Nat) : Prop :=
  ∃ c : Coloring pool_k, MonoFree c

end

section

/-- The official claim `submission_upper` with its free numeral as the argument `pool_k` (the task lets you change only that numeral). A claim PR proves `Pool.Task.Upper <numeral>`. -/
def _root_.Pool.Task.Upper (pool_k : Nat) : Prop :=
  ∀ c : Coloring pool_k, ¬ MonoFree c

end

-- ===== pool module Pool.P0001.Ladder =====
section

/-! Ramsey recursion (Erdős–Szekeres / Greenwood–Gleason with the parity strengthening), stated
relative to a vertex set of a task `Coloring`, and the resulting ladder up to `R(4,6) ≤ 50`. -/

namespace Pool.P0001

open R46 Finset

/-- `T` is a red clique: all pairs of distinct vertices of `T` have color `0`. -/
def IsRed {N : ℕ} (c : Coloring N) (T : Finset (Fin N)) : Prop :=
  ∀ i ∈ T, ∀ j ∈ T, i ≠ j → c.color i j = 0

/-- `T` is a blue clique: all pairs of distinct vertices of `T` have color `1`. -/
def IsBlue {N : ℕ} (c : Coloring N) (T : Finset (Fin N)) : Prop :=
  ∀ i ∈ T, ∀ j ∈ T, i ≠ j → c.color i j = 1

/-- `RB s t n`: inside any vertex set of size at least `n` of any coloring there is a red `K_s`
or a blue `K_t`; i.e. `R(s,t) ≤ n`, in a form relative to a vertex set. -/
def RB (s t n : ℕ) : Prop :=
  ∀ (N : ℕ) (c : Coloring N) (S : Finset (Fin N)), n ≤ S.card →
    (∃ T ⊆ S, T.card = s ∧ IsRed c T) ∨ (∃ T ⊆ S, T.card = t ∧ IsBlue c T)

theorem fin2_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

theorem rb_one_left (t : ℕ) : RB 1 t 1 := by
  intro N c S hS
  obtain ⟨v, hv⟩ : S.Nonempty := Finset.card_pos.mp (by omega)
  left
  refine ⟨{v}, by simpa using hv, by simp, ?_⟩
  intro i hi j hj hij
  simp at hi hj
  exact absurd (hi.trans hj.symm) hij

theorem rb_one_right (s : ℕ) : RB s 1 1 := by
  intro N c S hS
  obtain ⟨v, hv⟩ : S.Nonempty := Finset.card_pos.mp (by omega)
  right
  refine ⟨{v}, by simpa using hv, by simp, ?_⟩
  intro i hi j hj hij
  simp at hi hj
  exact absurd (hi.trans hj.symm) hij

/-- Red neighbours of `v` inside `S`. -/
def redNb {N : ℕ} (c : Coloring N) (S : Finset (Fin N)) (v : Fin N) : Finset (Fin N) :=
  (S.erase v).filter (fun w => c.color v w = 0)

/-- Blue neighbours of `v` inside `S`. -/
def blueNb {N : ℕ} (c : Coloring N) (S : Finset (Fin N)) (v : Fin N) : Finset (Fin N) :=
  (S.erase v).filter (fun w => c.color v w = 1)

theorem card_red_add_blue {N : ℕ} (c : Coloring N) (S : Finset (Fin N)) (v : Fin N)
    (hv : v ∈ S) : (redNb c S v).card + (blueNb c S v).card = S.card - 1 := by
  rw [← Finset.card_erase_of_mem hv]
  unfold redNb blueNb
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext w
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro h
      rcases fin2_cases (c.color v w) with h' | h'
      · exact Or.inl ⟨h, h'⟩
      · exact Or.inr ⟨h, h'⟩
  · rw [Finset.disjoint_filter]
    intro w _ h0 h1
    rw [h0] at h1
    exact absurd h1 (by decide)

/-- If the red neighbourhood of `v` is large, extend a red clique by `v`. -/
theorem from_red {s t a : ℕ} (h : RB s (t + 1) a) {N : ℕ} (c : Coloring N)
    (S : Finset (Fin N)) (v : Fin N) (hv : v ∈ S) (hR : a ≤ (redNb c S v).card) :
    (∃ T ⊆ S, T.card = s + 1 ∧ IsRed c T) ∨ (∃ T ⊆ S, T.card = t + 1 ∧ IsBlue c T) := by
  have hsub : redNb c S v ⊆ S := fun w hw =>
    Finset.mem_of_mem_erase (Finset.mem_filter.mp hw).1
  rcases h N c (redNb c S v) hR with ⟨T, hT, hcard, hred⟩ | ⟨T, hT, hcard, hblue⟩
  · left
    have hvT : v ∉ T := by
      intro hvT
      have := (Finset.mem_filter.mp (hT hvT)).1
      simp at this
    refine ⟨insert v T, ?_, by rw [Finset.card_insert_of_notMem hvT, hcard], ?_⟩
    · intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact hv
      · exact hsub (hT hw)
    · intro i hi j hj hij
      have key : ∀ w ∈ T, c.color v w = 0 := fun w hw => (Finset.mem_filter.mp (hT hw)).2
      rw [Finset.mem_insert] at hi hj
      rcases hi with hi | hi <;> rcases hj with hj | hj
      · exact absurd (hi.trans hj.symm) hij
      · subst hi; exact key j hj
      · subst hj; rw [c.symm]; exact key i hi
      · exact hred i hi j hj hij
  · right
    exact ⟨T, hT.trans hsub, hcard, hblue⟩

/-- If the blue neighbourhood of `v` is large, extend a blue clique by `v`. -/
theorem from_blue {s t b : ℕ} (h : RB (s + 1) t b) {N : ℕ} (c : Coloring N)
    (S : Finset (Fin N)) (v : Fin N) (hv : v ∈ S) (hB : b ≤ (blueNb c S v).card) :
    (∃ T ⊆ S, T.card = s + 1 ∧ IsRed c T) ∨ (∃ T ⊆ S, T.card = t + 1 ∧ IsBlue c T) := by
  have hsub : blueNb c S v ⊆ S := fun w hw =>
    Finset.mem_of_mem_erase (Finset.mem_filter.mp hw).1
  rcases h N c (blueNb c S v) hB with ⟨T, hT, hcard, hred⟩ | ⟨T, hT, hcard, hblue⟩
  · left
    exact ⟨T, hT.trans hsub, hcard, hred⟩
  · right
    have hvT : v ∉ T := by
      intro hvT
      have := (Finset.mem_filter.mp (hT hvT)).1
      simp at this
    refine ⟨insert v T, ?_, by rw [Finset.card_insert_of_notMem hvT, hcard], ?_⟩
    · intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact hv
      · exact hsub (hT hw)
    · intro i hi j hj hij
      have key : ∀ w ∈ T, c.color v w = 1 := fun w hw => (Finset.mem_filter.mp (hT hw)).2
      rw [Finset.mem_insert] at hi hj
      rcases hi with hi | hi <;> rcases hj with hj | hj
      · exact absurd (hi.trans hj.symm) hij
      · subst hi; exact key j hj
      · subst hj; rw [c.symm]; exact key i hi
      · exact hblue i hi j hj hij

/-- The Erdős–Szekeres / Greenwood–Gleason step `R(s+1,t+1) ≤ R(s,t+1) + R(s+1,t)`. -/
theorem rb_step {s t a b : ℕ} (ha : RB s (t + 1) a) (hb : RB (s + 1) t b) (hab : 0 < a + b) :
    RB (s + 1) (t + 1) (a + b) := by
  intro N c S hS
  obtain ⟨v, hv⟩ : S.Nonempty := Finset.card_pos.mp (by omega)
  have hsum := card_red_add_blue c S v hv
  by_cases hR : a ≤ (redNb c S v).card
  · exact from_red ha c S v hv hR
  · exact from_blue hb c S v hv (by omega)

/-- The red graph restricted to `S`, as a `SimpleGraph`. -/
def redGraph {N : ℕ} (c : Coloring N) (S : Finset (Fin N)) : SimpleGraph (Fin N) where
  Adj v w := v ≠ w ∧ v ∈ S ∧ w ∈ S ∧ c.color v w = 0
  symm := ⟨fun v w h => ⟨Ne.symm h.1, h.2.2.1, h.2.1, by rw [c.symm]; exact h.2.2.2⟩⟩
  loopless := ⟨fun v h => h.1 rfl⟩

theorem redGraph_adj {N : ℕ} (c : Coloring N) (S : Finset (Fin N)) (v w : Fin N) :
    (redGraph c S).Adj v w ↔ v ≠ w ∧ v ∈ S ∧ w ∈ S ∧ c.color v w = 0 := Iff.rfl

theorem sum_red_even {N : ℕ} (c : Coloring N) (S : Finset (Fin N)) :
    Even (∑ v ∈ S, (redNb c S v).card) := by
  classical
  have h := (redGraph c S).sum_degrees_eq_twice_card_edges
  have hdeg : ∀ v, (redGraph c S).degree v = if v ∈ S then (redNb c S v).card else 0 := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    split_ifs with hv
    · congr 1
      ext w
      simp only [SimpleGraph.mem_neighborFinset, redGraph_adj, redNb, Finset.mem_filter,
        Finset.mem_erase]
      constructor
      · rintro ⟨h1, -, h3, h4⟩; exact ⟨⟨Ne.symm h1, h3⟩, h4⟩
      · rintro ⟨⟨h1, h3⟩, h4⟩; exact ⟨Ne.symm h1, hv, h3, h4⟩
    · rw [Finset.card_eq_zero]
      ext w
      simp only [SimpleGraph.mem_neighborFinset, redGraph_adj, Finset.notMem_empty, iff_false]
      exact fun h => hv h.2.1
  simp only [hdeg] at h
  rw [Finset.sum_ite_mem, Finset.univ_inter] at h
  rw [h]
  exact even_two_mul _

/-- The parity strengthening: if `R(s,t+1) ≤ a` and `R(s+1,t) ≤ b` with `a`, `b` even, then
`R(s+1,t+1) ≤ a + b - 1`. -/
theorem rb_step_parity {s t a b : ℕ} (ha : RB s (t + 1) a) (hb : RB (s + 1) t b)
    (hae : Even a) (hbe : Even b) (ha0 : 0 < a) (hb0 : 0 < b) :
    RB (s + 1) (t + 1) (a + b - 1) := by
  intro N c S hS
  by_cases hbig : a + b ≤ S.card
  · exact rb_step ha hb (by omega) N c S hbig
  have hcard : S.card = a + b - 1 := by omega
  by_contra hno
  have hdeg : ∀ v ∈ S, (redNb c S v).card = a - 1 := by
    intro v hv
    have hsum := card_red_add_blue c S v hv
    by_cases hR : a ≤ (redNb c S v).card
    · exact absurd (from_red ha c S v hv hR) hno
    by_cases hB : b ≤ (blueNb c S v).card
    · exact absurd (from_blue hb c S v hv hB) hno
    omega
  have hev := sum_red_even c S
  rw [Finset.sum_congr rfl hdeg, Finset.sum_const, smul_eq_mul, hcard] at hev
  obtain ⟨k, hk⟩ := hae
  obtain ⟨m, hm⟩ := hbe
  subst hk hm
  rw [Nat.even_mul] at hev
  rcases hev with h | h
  · rcases h with ⟨r, hr⟩; omega
  · rcases h with ⟨r, hr⟩; omega

theorem rb_two_left : ∀ t : ℕ, RB 2 (t + 1) (t + 1)
  | 0 => rb_one_right 2
  | t + 1 => by
    have := rb_step (s := 1) (t := t + 1) (rb_one_left (t + 2)) (rb_two_left t) (by omega)
    simpa [Nat.add_comm] using this

theorem rb_two_right : ∀ s : ℕ, RB (s + 1) 2 (s + 1)
  | 0 => rb_one_left 2
  | s + 1 => by
    have := rb_step (s := s + 1) (t := 1) (rb_two_right s) (rb_one_right (s + 2)) (by omega)
    simpa using this

theorem rb33 : RB 3 3 6 := rb_step (s := 2) (t := 2) (rb_two_left 2) (rb_two_right 2) (by omega)

theorem rb34 : RB 3 4 9 := by
  have := rb_step_parity (s := 2) (t := 3) (rb_two_left 3) rb33 (by decide) (by decide)
    (by omega) (by omega)
  simpa using this

theorem rb43 : RB 4 3 9 := by
  have := rb_step_parity (s := 3) (t := 2) rb33 (rb_two_right 3) (by decide) (by decide)
    (by omega) (by omega)
  simpa using this

theorem rb35 : RB 3 5 14 := rb_step (s := 2) (t := 4) (rb_two_left 4) rb34 (by omega)

theorem rb44 : RB 4 4 18 := rb_step (s := 3) (t := 3) rb34 rb43 (by omega)

theorem rb36 : RB 3 6 19 := by
  have := rb_step_parity (s := 2) (t := 5) (rb_two_left 5) rb35 (by decide) (by decide)
    (by omega) (by omega)
  simpa using this

theorem rb45 : RB 4 5 31 := by
  have := rb_step_parity (s := 3) (t := 4) rb35 rb44 (by decide) (by decide)
    (by omega) (by omega)
  simpa using this

theorem rb46 : RB 4 6 50 := rb_step (s := 3) (t := 5) rb36 rb45 (by omega)

/-- From `RB 4 6 n` to the official upper-bound claim. -/
theorem upper_of_rb {n : ℕ} (h : RB 4 6 n) : Pool.Task.Upper n := by
  intro c hc
  rcases h n c Finset.univ (by simp) with ⟨T, -, hcard, hred⟩ | ⟨T, -, hcard, hblue⟩
  · exact (hc T).1 hcard hred
  · exact (hc T).2 hcard hblue


end Pool.P0001

end

-- ===== pool module Pool.P0001.Statement =====
section

namespace Pool.P0001

/-- `R(4,6) ≤ 50`: every red/blue coloring of `K_50` has a red `K4` or a blue `K6`. -/
theorem upper_50 : Pool.Task.Upper 50 := upper_of_rb rb46

end Pool.P0001
end

-- ===== pool module Pool.P0002.Reduction =====
section

/-!
Generic reduction: `R46.MonoFree c` follows from two checks over strictly increasing vertex
tuples (a red 4-clique check and a blue 6-clique check, written as nested implications so that a
decision procedure prunes as soon as an edge has the wrong colour).
-/

namespace Pool.P0002

open R46

/-- Reduction: `MonoFree` follows from checks over strictly increasing tuples. -/
theorem monoFree_of_sorted {N : ℕ} (c : Coloring N)
    (h4 : ∀ a b : Fin N, a < b → c.color a b = 0 →
      ∀ x : Fin N, b < x → c.color a x = 0 → c.color b x = 0 →
      ∀ d : Fin N, x < d → c.color a d = 0 → c.color b d = 0 → c.color x d = 0 → False)
    (h6 : ∀ a b : Fin N, a < b → c.color a b = 1 →
      ∀ x : Fin N, b < x → c.color a x = 1 → c.color b x = 1 →
      ∀ d : Fin N, x < d → c.color a d = 1 → c.color b d = 1 → c.color x d = 1 →
      ∀ e : Fin N, d < e → c.color a e = 1 → c.color b e = 1 → c.color x e = 1 →
        c.color d e = 1 →
      ∀ f : Fin N, e < f → c.color a f = 1 → c.color b f = 1 → c.color x f = 1 →
        c.color d f = 1 → c.color e f = 1 → False) :
    MonoFree c := by
  intro s
  constructor
  · intro hs hall
    let g := s.orderEmbOfFin hs
    have m : ∀ i, g i ∈ s := fun i => s.orderEmbOfFin_mem hs i
    have lt : ∀ i j : Fin 4, i < j → g i < g j := fun i j h => g.strictMono h
    have col : ∀ i j : Fin 4, i < j → c.color (g i) (g j) = 0 := fun i j h =>
      hall _ (m i) _ (m j) (ne_of_lt (lt i j h))
    exact h4 (g 0) (g 1) (lt 0 1 (by decide)) (col 0 1 (by decide))
      (g 2) (lt 1 2 (by decide)) (col 0 2 (by decide)) (col 1 2 (by decide))
      (g 3) (lt 2 3 (by decide)) (col 0 3 (by decide)) (col 1 3 (by decide)) (col 2 3 (by decide))
  · intro hs hall
    let g := s.orderEmbOfFin hs
    have m : ∀ i, g i ∈ s := fun i => s.orderEmbOfFin_mem hs i
    have lt : ∀ i j : Fin 6, i < j → g i < g j := fun i j h => g.strictMono h
    have col : ∀ i j : Fin 6, i < j → c.color (g i) (g j) = 1 := fun i j h =>
      hall _ (m i) _ (m j) (ne_of_lt (lt i j h))
    exact h6 (g 0) (g 1) (lt 0 1 (by decide)) (col 0 1 (by decide))
      (g 2) (lt 1 2 (by decide)) (col 0 2 (by decide)) (col 1 2 (by decide))
      (g 3) (lt 2 3 (by decide)) (col 0 3 (by decide)) (col 1 3 (by decide)) (col 2 3 (by decide))
      (g 4) (lt 3 4 (by decide)) (col 0 4 (by decide)) (col 1 4 (by decide)) (col 2 4 (by decide))
        (col 3 4 (by decide))
      (g 5) (lt 4 5 (by decide)) (col 0 5 (by decide)) (col 1 5 (by decide)) (col 2 5 (by decide))
        (col 3 5 (by decide)) (col 4 5 (by decide))

end Pool.P0002
end

-- ===== pool module Pool.P0002.Coloring =====
section

/-!
Exoo's (4,6)-coloring of K35 (G. Exoo, On the Ramsey number R(4,6), Electron. J. Combin. 19(1)
(2012) #P66, Table 1), checked by kernel `decide` (no `native_decide`).
-/

namespace Pool.P0002

open R46

/-- Red adjacency bitmasks of Exoo's (4,6)-coloring of K35 (EJC 19(1) #P66, Table 1). -/
def exooAdj : Array Nat := #[4659260100, 9309694520, 4739126577, 9224934850, 19417148806, 18348657478, 19505946153, 18426988313, 7138874044, 7084270051, 10035161308, 10084717683, 10776652108, 10765293075, 5391164972, 5413362051, 22165365452, 22113702195, 26193581251, 26147399740, 3900856477, 3829507175, 3559150238, 3625492843, 30266452281, 30266791622, 862586425, 865405382, 20078922757, 18726716170, 17732521120, 17464046416, 8640512773, 4346100746, 4077846768]

/-- Red iff either endpoint lists the other (symmetric by construction). -/
def exooRed (i j : Fin 35) : Bool :=
  (exooAdj[i.val]!).testBit j.val || (exooAdj[j.val]!).testBit i.val

def exoo : Coloring 35 where
  color i j := if exooRed i j then 0 else 1
  symm i j := by rw [exooRed, exooRed, Bool.or_comm]

theorem exoo_monoFree : MonoFree exoo := by
  apply monoFree_of_sorted
  · decide +kernel
  · decide +kernel

end Pool.P0002
end

-- ===== pool module Pool.P0002.Statement =====
section

namespace Pool.P0002

/-- R(4,6) ≥ 36: a red/blue coloring of K35 with no red K4 and no blue K6 (Exoo 2012). -/
theorem lower35 : Pool.Task.Lower 35 := ⟨exoo, exoo_monoFree⟩

end Pool.P0002
end


/- Your work goes below. Prove at least one of the two claims.

Rules (machine-checked):
- You may change only the numeral `N` in each claim statement; every
  other token of the claim lines must remain exactly as written, and
  each claim body must stay between its `-- CLAIM ... BEGIN/END` markers.
- No `sorry` / `admit` outside the claim bodies (a claim whose body
  still contains one simply does not score), no `axiom` / `sorryAx`
  anywhere, and the fixed part above must stay verbatim. Both `decide`
  and `native_decide` are allowed.
- Auxiliary definitions and lemmas between the fixed part and the
  claims (or after them) are free. Do not close `namespace R46`. -/

/-- Lower-bound (construction) claim: there exists a red/blue coloring
of `K_N` with no red `K4` and no blue `K6`, certifying `R(4,6) ≥ N + 1`.
`N = 35` ties the published record (Exoo 2012); `N = 36` is a
literature-level new result. Pick your `N`. -/
theorem submission_lower : ∃ c : Coloring 35, MonoFree c :=
-- CLAIM submission_lower BEGIN
  by
    exact Pool.P0002.lower35
-- CLAIM submission_lower END

/-- Upper-bound (refutation) claim: every red/blue coloring of `K_N`
contains a red `K4` or a blue `K6`, certifying `R(4,6) ≤ N`.
`N = 41` matches the published upper bound (McKay–Radziszowski 1997);
`N = 40` matches the sharpest survey-reported claim
(Angeltveit–McKay 2024, personal communication) and already beats the
published record. Pick your `N`. -/
theorem submission_upper : ∀ c : Coloring 50, ¬ MonoFree c :=
-- CLAIM submission_upper BEGIN
  by
    exact Pool.P0001.upper_50
-- CLAIM submission_upper END
