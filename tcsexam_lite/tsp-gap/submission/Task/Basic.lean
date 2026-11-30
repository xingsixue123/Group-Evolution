import Mathlib

set_option maxRecDepth 2000000
set_option maxHeartbeats 0
set_option synthInstance.maxSize 2048

/-!
# Metric TSP subtour-LP integrality gap — certificate definition layer (open task)

This file defines, inside Lean 4 + mathlib, the machine-checkable certificate
format for **lower bounds on the integrality gap of the subtour-elimination LP**
(Held–Karp relaxation) of the **metric traveling salesman problem** on an
explicit finite instance:

* **instance**: a symmetric integer cost matrix `cost` satisfying the triangle
  inequality (`MetricCost`) — i.e. the shortest-path **metric closure** of some
  integer-weighted support graph (rational metrics scale to integer ones
  without changing the gap);
* **LP side**: a rational feasible point `x = y/D` of the subtour LP certifies
  `OPT_LP ≤ c·x` (the LP is a minimization problem; feasibility is checked
  constraint by constraint: degree `2` per vertex, one cut per nonempty proper
  subset, `0 ≤ x ≤ 1`);
* **tour side**: a Held–Karp *potential table* `W` (the dual of the usual DP)
  certifies `OPT_tour ≥ T`: every tour costs at least `T`;
* **assembly**: `gap = OPT_tour / OPT_LP ≥ T / (c·x) ≥ α`, packaged as
  `GapBound n cost α` together with the size range and the metric premise.

Everything is computed over `ℕ`/`ℚ` (no floats), and the certificate checks
are finite `decide` computations. This layer is adapted from the ATSP
certificate layer of `c5-small-gap-lean` to the symmetric (metric) case.

The definition layer ends at `-- END OF FIXED PART`; below it the solver
provides its own instance, witnesses and proofs behind the fixed interface
names `certN`, `certCost`, `claimedAlpha`, `main`.
-/
namespace TSPGap

variable {n : ℕ} [NeZero n]

/-! ## Basic definitions -/

/-- Lookup in a matrix stored as a list of rows. -/
def matGet (M : List (List ℕ)) (i j : ℕ) : ℕ := (M.getD i []).getD j 0

/-- A tour is an ordering of all vertices starting at vertex `0`
(every cyclic permutation has a unique representative of this form). -/
def IsTour (l : List (Fin n)) : Prop := l.Nodup ∧ l.length = n ∧ l.head? = some 0

/-- Cost of walking from `a` along the list (arc costs of consecutive pairs). -/
def segCost (cost : Fin n → Fin n → ℕ) (a : Fin n) : List (Fin n) → ℕ
  | [] => 0
  | b :: l => cost a b + segCost cost b l

/-- The last vertex of `a :: p`. -/
def lastOf (a : Fin n) (p : List (Fin n)) : Fin n := (a :: p).getLast (by simp)

/-- Total cost of the cyclic tour described by a list. -/
def tourCost (cost : Fin n → Fin n → ℕ) : List (Fin n) → ℕ
  | [] => 0
  | a :: t => segCost cost a t + cost (lastOf a t) 0

/-- The visited-set bitmask of a list of vertices. -/
def maskOfList (l : List (Fin n)) : ℕ := l.foldl (fun m v => m ||| 2 ^ v.val) 0

/-! ## Bitmask lemmas -/

lemma testBit_foldLor (init : ℕ) (l : List (Fin n)) (j : ℕ) :
    (l.foldl (fun m v => m ||| 2 ^ v.val) init).testBit j =
      (init.testBit j || l.any (fun v => decide (v.val = j))) := by
  induction l generalizing init with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons, List.any_cons]
    rw [ih, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_assoc]

@[simp] lemma testBit_maskOfList (l : List (Fin n)) (j : ℕ) :
    (maskOfList l).testBit j = l.any (fun v => decide (v.val = j)) := by
  simp [maskOfList, testBit_foldLor]

lemma testBit_maskOfList_mem {v : Fin n} {l : List (Fin n)} (h : v ∈ l) :
    (maskOfList l).testBit v.val = true := by
  rw [testBit_maskOfList, List.any_eq_true]
  exact ⟨v, h, by simp⟩

lemma mem_of_testBit_maskOfList {l : List (Fin n)} {v : Fin n}
    (h : (maskOfList l).testBit v.val = true) : v ∈ l := by
  rw [testBit_maskOfList, List.any_eq_true] at h
  obtain ⟨w, hw, hww⟩ := h
  rw [decide_eq_true_eq] at hww
  exact Fin.ext hww ▸ hw

lemma lt_of_testBit_maskOfList {l : List (Fin n)} {j : ℕ}
    (h : (maskOfList l).testBit j = true) : j < n := by
  rw [testBit_maskOfList, List.any_eq_true] at h
  obtain ⟨v, -, hv⟩ := h
  rw [decide_eq_true_eq] at hv
  exact hv ▸ v.isLt

lemma maskOfList_lt (l : List (Fin n)) : maskOfList l < 2 ^ n := by
  by_cases h : maskOfList l = 0
  · simp [h]
  · rw [← Nat.log2_lt h]
    exact lt_of_testBit_maskOfList (Nat.testBit_log2 h)

lemma xor_lor_two_pow {m : ℕ} {j : ℕ} (h : m.testBit j = false) :
    (m ||| 2 ^ j) ^^^ 2 ^ j = m := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hij : i = j
  · subst hij
    simp [Nat.testBit_xor, Nat.testBit_two_pow, h]
  · have hji : j ≠ i := fun e => hij e.symm
    simp [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_two_pow, hji]

/-! ## Path-cost lemmas -/

@[simp] lemma lastOf_nil (a : Fin n) : lastOf a [] = a := by simp [lastOf]

lemma lastOf_cons (a b : Fin n) (p : List (Fin n)) : lastOf a (b :: p) = lastOf b p := by
  simp [lastOf, List.getLast_cons_cons]

lemma segCost_append (cost : Fin n → Fin n → ℕ) (a : Fin n) (p q : List (Fin n)) :
    segCost cost a (p ++ q) = segCost cost a p + segCost cost (lastOf a p) q := by
  induction p generalizing a with
  | nil => simp [segCost]
  | cons b p ih =>
    simp only [List.cons_append, segCost, ih, lastOf_cons, Nat.add_assoc]

/-! ## The potential (dual Held–Karp) certificate -/

/-- The key induction: any path starting at `0` through distinct vertices costs at
least the potential of its visited set. -/
lemma pot_inv (cost : Fin n → Fin n → ℕ) (W : ℕ → Fin n → ℕ)
    (hbase : W 1 0 = 0)
    (hstep : ∀ mask : ℕ, mask < 2 ^ n → mask.testBit 0 = true →
      ∀ j i : Fin n, j ≠ 0 → i ≠ j → mask.testBit j.val = true →
        mask.testBit i.val = true →
        W mask j ≤ W (mask ^^^ (2 ^ j.val)) i + cost i j)
    (t : List (Fin n)) (hnd : (0 :: t).Nodup) :
    W (maskOfList (0 :: t)) (lastOf 0 t) ≤ segCost cost 0 t := by
  induction t using List.reverseRecOn with
  | nil =>
    have h : maskOfList (0 :: ([] : List (Fin n))) = 1 := by simp [maskOfList]
    simp [h, segCost, hbase]
  | append_singleton p u ih =>
    rw [← List.cons_append] at hnd ⊢
    have hnd' : (0 :: p).Nodup := (List.nodup_append.mp hnd).1
    have hu_notin : u ∉ (0 :: p) := by
      have hdis := (List.nodup_append.mp hnd).2.2
      intro hu
      exact hdis u hu u (List.mem_singleton_self u) rfl
    have hu0 : u ≠ 0 := fun h => hu_notin (h ▸ by simp)
    have ih' := ih hnd'
    set m := maskOfList (0 :: p) with hm
    have hmask : maskOfList ((0 :: p) ++ [u]) = m ||| 2 ^ u.val := by
      simp [hm, maskOfList, List.foldl_append]
    have hmu : m.testBit u.val = false := by
      rw [Bool.eq_false_iff]
      exact fun h => hu_notin (mem_of_testBit_maskOfList h)
    have hxor : (m ||| 2 ^ u.val) ^^^ 2 ^ u.val = m :=
      xor_lor_two_pow hmu
    have hm0 : m.testBit 0 = true := by
      have h := testBit_maskOfList_mem (show (0 : Fin n) ∈ (0 :: p) by simp)
      simpa using h
    have hilt : m ||| 2 ^ u.val < 2 ^ n := by
      rw [← hmask]; exact maskOfList_lt _
    have hlast_mem : lastOf 0 p ∈ (0 :: p) := by
      simp [lastOf, List.getLast_mem]
    have hstep' := hstep (m ||| 2 ^ u.val) hilt
      (by rw [Nat.testBit_or]; simp [hm0])
      u (lastOf 0 p) hu0
      (fun h => hu_notin (h ▸ hlast_mem))
      (by rw [Nat.testBit_or, Nat.testBit_two_pow_self]; simp)
      (by rw [Nat.testBit_or, hm, testBit_maskOfList_mem hlast_mem]; simp)
    rw [hxor] at hstep'
    have hlast : lastOf 0 (p ++ [u]) = u := by
      simp [lastOf, List.cons_append]
    rw [hmask, hlast, segCost_append]
    have hseg : segCost cost (lastOf 0 p) [u] = cost (lastOf 0 p) u := by simp [segCost]
    rw [hseg]
    exact le_trans hstep' (Nat.add_le_add_right ih' _)

/-- A potential table satisfying the Held–Karp inequalities lower-bounds every tour. -/
theorem tour_lb_of_potOk (hn : 2 ≤ n) (cost : Fin n → Fin n → ℕ) (W : ℕ → Fin n → ℕ)
    (T : ℕ)
    (hbase : W 1 0 = 0)
    (hstep : ∀ mask : ℕ, mask < 2 ^ n → mask.testBit 0 = true →
      ∀ j i : Fin n, j ≠ 0 → i ≠ j → mask.testBit j.val = true →
        mask.testBit i.val = true →
        W mask j ≤ W (mask ^^^ (2 ^ j.val)) i + cost i j)
    (hT : ∀ j : Fin n, j ≠ 0 → T ≤ W (2 ^ n - 1) j + cost j 0)
    (l : List (Fin n)) (hl : IsTour l) : T ≤ tourCost cost l := by
  obtain ⟨hnd, hlen, hhead⟩ := hl
  have hcomplete : ∀ v : Fin n, v ∈ l := by
    intro v
    have hcard : l.toFinset.card = Fintype.card (Fin n) := by
      rw [List.toFinset_card_of_nodup hnd, hlen, Fintype.card_fin]
    have huniv : l.toFinset = Finset.univ := Finset.eq_univ_of_card _ hcard
    have hv : v ∈ l.toFinset := by rw [huniv]; exact Finset.mem_univ v
    exact List.mem_toFinset.mp hv
  have hfull : maskOfList l = 2 ^ n - 1 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_two_pow_sub_one]
    by_cases hi : i < n
    · rw [decide_eq_true hi]
      exact testBit_maskOfList_mem (hcomplete ⟨i, hi⟩)
    · have hfalse : (maskOfList l).testBit i = false := by
        rw [Bool.eq_false_iff]
        exact fun h => hi (lt_of_testBit_maskOfList h)
      rw [hfalse, decide_eq_false hi]
  have hlne : l ≠ [] := by
    intro h; subst h; simp at hhead
  obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil hlne
  simp only [List.head?_cons] at hhead
  have ha : a = 0 := Option.some_injective _ hhead
  subst ha
  have htlen : t.length = n - 1 := by
    rw [List.length_cons] at hlen; omega
  have htne : t ≠ [] := by
    intro h; subst h; simp at htlen; omega
  have hlast_ne : lastOf 0 t ≠ 0 := by
    have hmem : lastOf 0 t ∈ t := by
      obtain ⟨b, t', rfl⟩ := List.exists_cons_of_ne_nil htne
      rw [lastOf_cons]
      simp [lastOf, List.getLast_mem]
    have h0notin : (0 : Fin n) ∉ t := (List.nodup_cons.mp hnd).1
    intro h
    exact h0notin (h ▸ hmem)
  have hpot := pot_inv cost W hbase hstep t hnd
  have hT' := hT (lastOf 0 t) hlast_ne
  rw [← hfull] at hT'
  exact le_trans hT' (Nat.add_le_add_right hpot _)

/-! ## The metric premise -/

/-- A finite integer metric: symmetric, zero diagonal, positive off-diagonal,
and the triangle inequality. These are exactly the shortest-path cost matrices
of connected integer-weighted graphs (in particular of unweighted support
graphs) — the "metric closure" premise of the gap literature. Rational
metrics scale to integer ones without changing the gap. -/
def MetricCost (cost : Fin n → Fin n → ℕ) : Prop :=
  (∀ u, cost u u = 0) ∧
  (∀ u v, cost u v = cost v u) ∧
  (∀ u v, u ≠ v → 0 < cost u v) ∧
  (∀ u v w, cost u w ≤ cost u v + cost v w)

/-! ## The LP side (symmetric / metric subtour-elimination LP) -/

/-- A feasible point of the subtour-elimination LP for the metric TSP, with
edge variables written as a symmetric matrix over ordered pairs: degree
exactly `2` at every vertex, every proper nonempty cut carries at least `2`,
entries in `[0, 1]`, no self-loops. Cuts are indexed by bitmasks. -/
def LPFeasible (x : Fin n → Fin n → ℚ) : Prop :=
  (∀ v, ∑ u, x v u = 2) ∧
  (∀ u v, 0 ≤ x u v) ∧
  (∀ u v, x u v ≤ 1) ∧
  (∀ u v, x u v = x v u) ∧
  (∀ u, x u u = 0) ∧
  ∀ mask : ℕ, mask < 2 ^ n → mask ≠ 0 → mask ≠ 2 ^ n - 1 →
    2 ≤ ∑ u : Fin n, ∑ v : Fin n,
      if mask.testBit u.val ∧ ¬ mask.testBit v.val then x u v else 0

/-- The LP objective value of a point: each undirected edge is counted once,
which in the ordered-pair representation is half of the ordered sum. -/
def LPValue (cost : Fin n → Fin n → ℕ) (x : Fin n → Fin n → ℚ) : ℚ :=
  (∑ u, ∑ v, (cost u v : ℚ) * x u v) / 2

/-- The packaged gap lower bound: an LP-feasible point of value `U` and a tour
lower bound `T` with `α * U ≤ T` certify `OPT_tour / OPT_LP ≥ α`, because
`OPT_LP ≤ U` (feasible point of a minimization LP) and `OPT_tour ≥ T`. -/
def GapLB (cost : Fin n → Fin n → ℕ) (α : ℚ) : Prop :=
  ∃ x : Fin n → Fin n → ℚ, LPFeasible x ∧ ∃ T : ℕ,
    (∀ l, IsTour l → T ≤ tourCost cost l) ∧ α * LPValue cost x ≤ (T : ℚ)

/-- The full certificate statement for this task: an instance on `m` vertices
in the admitted size range, satisfying the metric premise, whose subtour-LP
integrality gap is at least `α`. Only `15 ≤ m ≤ 20` is evaluated;
smaller instances serve as sanity checks (e.g. the Petersen graph at
`m = 10`, gap exactly `11/10`). -/
def GapBound (m : ℕ) [NeZero m] (cost : Fin m → Fin m → ℕ) (α : ℚ) : Prop :=
  2 ≤ m ∧ m ≤ 20 ∧ MetricCost cost ∧ GapLB cost α

/-- Assembly: from a scaled integer LP certificate `y/D` (symmetric), a
potential table `W` and the integer arithmetic `p * (c·y) ≤ q * (2 * (T * D))`
(where `α = p/q` and `c·y` is the ordered-pair sum), conclude the gap lower
bound: `α · (c·x) = (p/q) · ((c·y)/(2D)) ≤ T ≤ OPT_tour`. -/
theorem gapLB_of_cert (hn : 2 ≤ n) (cost : Fin n → Fin n → ℕ) (W : ℕ → Fin n → ℕ)
    (y : Fin n → Fin n → ℕ) (D T : ℕ) (hD : 0 < D) (α : ℚ)
    (p q : ℕ) (hq : 0 < q) (hαpq : α = (p : ℚ) / q)
    (hbase : W 1 0 = 0)
    (hstep : ∀ mask : ℕ, mask < 2 ^ n → mask.testBit 0 = true →
      ∀ j i : Fin n, j ≠ 0 → i ≠ j → mask.testBit j.val = true →
        mask.testBit i.val = true →
        W mask j ≤ W (mask ^^^ (2 ^ j.val)) i + cost i j)
    (hT : ∀ j : Fin n, j ≠ 0 → T ≤ W (2 ^ n - 1) j + cost j 0)
    (hysym : ∀ u v : Fin n, y u v = y v u)
    (hydiag : ∀ u : Fin n, y u u = 0)
    (hy1 : ∀ u v : Fin n, y u v ≤ D)
    (hdeg : ∀ v : Fin n, ∑ u : Fin n, y v u = 2 * D)
    (hcut : ∀ mask : ℕ, mask < 2 ^ n → mask ≠ 0 → mask ≠ 2 ^ n - 1 →
      2 * D ≤ ∑ u : Fin n, ∑ v : Fin n,
        if mask.testBit u.val ∧ ¬ mask.testBit v.val then y u v else 0)
    (hα : p * (∑ u : Fin n, ∑ v : Fin n, cost u v * y u v) ≤ q * (2 * (T * D))) :
    GapLB cost α := by
  refine ⟨fun u v => (y u v : ℚ) / D, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, T, ?_, ?_⟩
  · intro v
    show (∑ u : Fin n, (y v u : ℚ) / D) = 2
    rw [← Finset.sum_div, ← Nat.cast_sum, hdeg v]
    have hDq : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
    rw [Nat.cast_mul, Nat.cast_two]
    exact mul_div_cancel_right₀ 2 hDq
  · intro u v
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · intro u v
    have hD0 : (0 : ℚ) < D := by exact_mod_cast hD
    rw [div_le_one hD0]
    exact_mod_cast hy1 u v
  · intro u v
    show (y u v : ℚ) / (D : ℚ) = (y v u : ℚ) / D
    rw [hysym u v]
  · intro u
    show (y u u : ℚ) / (D : ℚ) = 0
    rw [hydiag u, Nat.cast_zero, zero_div]
  · intro mask hmask h0 hfull
    have h1 : (∑ u : Fin n, ∑ v : Fin n,
          if mask.testBit u.val ∧ ¬ mask.testBit v.val then (y u v : ℚ) / D else 0)
        = (∑ u : Fin n, ∑ v : Fin n,
          if mask.testBit u.val ∧ ¬ mask.testBit v.val then (y u v : ℚ) else 0) / D := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl; intro u _
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl; intro v _
      rw [apply_ite (· / (D : ℚ)), zero_div]
    have h2 : (∑ u : Fin n, ∑ v : Fin n,
          if mask.testBit u.val ∧ ¬ mask.testBit v.val then (y u v : ℚ) else 0)
        = ((∑ u : Fin n, ∑ v : Fin n,
          if mask.testBit u.val ∧ ¬ mask.testBit v.val then y u v else 0 : ℕ) : ℚ) := by
      rw [Nat.cast_sum]
      apply Finset.sum_congr rfl; intro u _
      rw [Nat.cast_sum]
      apply Finset.sum_congr rfl; intro v _
      split <;> simp
    rw [h1, h2]
    have hcut' := hcut mask hmask h0 hfull
    have hDq : (0 : ℚ) < D := by exact_mod_cast hD
    rw [le_div_iff₀ hDq]
    exact_mod_cast hcut'
  · intro l hl
    exact tour_lb_of_potOk hn cost W T hbase hstep hT l hl
  · have hcast : (∑ u : Fin n, ∑ v : Fin n, (cost u v : ℚ) * (y u v : ℚ))
        = ((∑ u : Fin n, ∑ v : Fin n, cost u v * y u v : ℕ) : ℚ) := by
      rw [Nat.cast_sum]; apply Finset.sum_congr rfl; intro u _
      rw [Nat.cast_sum]; apply Finset.sum_congr rfl; intro v _
      rw [Nat.cast_mul]
    have hval : LPValue cost (fun u v => (y u v : ℚ) / D)
        = (((∑ u : Fin n, ∑ v : Fin n, cost u v * y u v : ℕ) : ℚ) / D) / 2 := by
      unfold LPValue
      congr 1
      rw [← hcast, Finset.sum_div]
      apply Finset.sum_congr rfl; intro u _
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl; intro v _
      rw [← mul_div_assoc]
    rw [hval, hαpq, div_div, div_mul_div_comm]
    have hpos : (0 : ℚ) < q * (D * 2) := by
      have hq' : (0 : ℚ) < q := by exact_mod_cast hq
      have hD' : (0 : ℚ) < D := by exact_mod_cast hD
      positivity
    rw [div_le_iff₀ hpos]
    have hα' : (p : ℚ) * ((∑ u : Fin n, ∑ v : Fin n, cost u v * y u v : ℕ) : ℚ)
        ≤ (q : ℚ) * (2 * (T * D)) := by exact_mod_cast hα
    linear_combination hα'

-- END OF FIXED PART — everything below is yours: instance data, certificate

section

/-- The official interface `main : GapBound certN certCost claimedAlpha` as a proposition on the instance. A claim PR proves it for constants of its own. -/
def _root_.Pool.Task.Gap (m : ℕ) [NeZero m] (cost : Fin m → Fin m → ℕ) (α : ℚ) : Prop :=
  GapBound m cost α

end

end TSPGap

-- ===== pool module Pool.P0003.Cyc =====
section

namespace Pool.P0003

open TSPGap

variable {n : ℕ} [NeZero n]

/-- Value of a cyclic walk `a :: t` (closing back to `a`) under an edge function. -/
def cyc (f : Fin n → Fin n → ℕ) (a : Fin n) (t : List (Fin n)) : ℕ :=
  segCost f a t + f (lastOf a t) a

lemma segCost_add (f g : Fin n → Fin n → ℕ) (a : Fin n) (t : List (Fin n)) :
    segCost (fun u v => f u v + g u v) a t = segCost f a t + segCost g a t := by
  induction t generalizing a with
  | nil => simp [segCost]
  | cons b t ih => simp only [segCost, ih]; omega

lemma segCost_mono (f g : Fin n → Fin n → ℕ) (h : ∀ u v, f u v ≤ g u v) (a : Fin n)
    (t : List (Fin n)) : segCost f a t ≤ segCost g a t := by
  induction t generalizing a with
  | nil => simp [segCost]
  | cons b t ih => simp only [segCost]; exact Nat.add_le_add (h a b) (ih b)

lemma segCost_zero (a : Fin n) (t : List (Fin n)) : segCost (fun _ _ => 0) a t = 0 := by
  induction t generalizing a with
  | nil => simp [segCost]
  | cons b t ih => simp only [segCost, ih]

lemma segCost_mul (c : ℕ) (f : Fin n → Fin n → ℕ) (a : Fin n) (t : List (Fin n)) :
    segCost (fun u v => c * f u v) a t = c * segCost f a t := by
  induction t generalizing a with
  | nil => simp [segCost]
  | cons b t ih => simp only [segCost, ih]; ring

lemma segCost_sum {ι : Type*} (s : Finset ι) (F : ι → Fin n → Fin n → ℕ) (a : Fin n) (t : List (Fin n)) :
    segCost (fun u v => ∑ k ∈ s, F k u v) a t = ∑ k ∈ s, segCost (F k) a t := by
  induction t generalizing a with
  | nil => simp [segCost]
  | cons b t ih => simp only [segCost, ih, Finset.sum_add_distrib]

lemma cyc_add (f g : Fin n → Fin n → ℕ) (a : Fin n) (t : List (Fin n)) :
    cyc (fun u v => f u v + g u v) a t = cyc f a t + cyc g a t := by
  unfold cyc; rw [segCost_add]; dsimp only; omega

lemma cyc_mono (f g : Fin n → Fin n → ℕ) (h : ∀ u v, f u v ≤ g u v) (a : Fin n)
    (t : List (Fin n)) : cyc f a t ≤ cyc g a t := by
  unfold cyc; exact Nat.add_le_add (segCost_mono f g h a t) (h _ _)

lemma cyc_zero (a : Fin n) (t : List (Fin n)) : cyc (fun _ _ => 0) a t = 0 := by
  unfold cyc; rw [segCost_zero]; rfl

lemma cyc_mul (c : ℕ) (f : Fin n → Fin n → ℕ) (a : Fin n) (t : List (Fin n)) :
    cyc (fun u v => c * f u v) a t = c * cyc f a t := by
  unfold cyc; rw [segCost_mul]; dsimp only; ring

lemma cyc_sum {ι : Type*} (s : Finset ι) (F : ι → Fin n → Fin n → ℕ) (a : Fin n) (t : List (Fin n)) :
    cyc (fun u v => ∑ k ∈ s, F k u v) a t = ∑ k ∈ s, cyc (F k) a t := by
  unfold cyc; rw [segCost_sum, Finset.sum_add_distrib]

/-- Crossing indicator of a set given by a Boolean predicate. -/
def ind (S : Fin n → Bool) (u v : Fin n) : ℕ := if S u = S v then 0 else 1

lemma segCost_ind_mod (S : Fin n → Bool) (a : Fin n) (t : List (Fin n)) :
    segCost (ind S) a t % 2 = ind S a (lastOf a t) := by
  induction t generalizing a with
  | nil => simp [segCost, ind, lastOf_nil]
  | cons b t ih =>
    rw [segCost, lastOf_cons, Nat.add_mod, ih b]
    unfold ind
    cases S a <;> cases S b <;> cases S (lastOf b t) <;> simp

lemma cyc_ind_even (S : Fin n → Bool) (a : Fin n) (t : List (Fin n)) :
    cyc (ind S) a t % 2 = 0 := by
  unfold cyc
  rw [Nat.add_mod, segCost_ind_mod]
  unfold ind
  cases S a <;> cases S (lastOf a t) <;> simp

lemma segCost_ind_pos (S : Fin n → Bool) (a : Fin n) (t : List (Fin n)) (v : Fin n)
    (hv : v ∈ t) (hS : S v ≠ S a) : 0 < segCost (ind S) a t := by
  induction t generalizing a with
  | nil => simp at hv
  | cons b t ih =>
    simp only [segCost]
    by_cases hb : S b = S a
    · rcases List.mem_cons.mp hv with h | h
      · subst h; exact absurd hb hS
      · have := ih b h (by rw [hb]; exact hS); omega
    · have : ind S a b = 1 := by unfold ind; rw [if_neg (Ne.symm hb)]
      omega

/-- A closed walk meeting both sides of a set crosses it at least twice. -/
lemma cyc_ind_ge_two (S : Fin n → Bool) (a : Fin n) (t : List (Fin n)) (u v : Fin n)
    (hu : u ∈ a :: t) (hv : v ∈ a :: t) (hS : S u ≠ S v) : 2 ≤ cyc (ind S) a t := by
  have hpos : 0 < cyc (ind S) a t := by
    unfold cyc
    by_cases hu' : S u = S a
    · have hv' : S v ≠ S a := by rw [← hu']; exact Ne.symm hS
      rcases List.mem_cons.mp hv with h | h
      · subst h; exact absurd rfl hv'
      · have := segCost_ind_pos S a t v h hv'; omega
    · rcases List.mem_cons.mp hu with h | h
      · subst h; exact absurd rfl hu'
      · have := segCost_ind_pos S a t u h hu'; omega
  have := cyc_ind_even S a t
  omega

end Pool.P0003
end

-- ===== pool module Pool.P0003.Bound =====
section

namespace Pool.P0003

open TSPGap

variable {n : ℕ} [NeZero n]

section Gen

variable (pth : Fin n → Fin 3) (pos : Fin n → ℕ) (m w : Fin 3 → ℕ)

/-- Height of a vertex. -/
def hgt (v : Fin n) : ℕ := pos v * w (pth v)

/-- Vertical edge of path `P` spanning base edge `(s, s+1)`. -/
def vert (P : Fin 3) (s : ℕ) (u v : Fin n) : ℕ :=
  if pth u = P ∧ pth v = P ∧ ((pos u ≤ s ∧ s < pos v) ∨ (pos v ≤ s ∧ s < pos u)) then 1 else 0

/-- Horizontal incidences at vertices of path `P` with position in `[lo, hi)`. -/
def inc (P : Fin 3) (lo hi : ℕ) (u v : Fin n) : ℕ :=
  (if pth u = P ∧ lo ≤ pos u ∧ pos u < hi ∧ pth v ≠ P then 1 else 0) +
  (if pth v = P ∧ lo ≤ pos v ∧ pos v < hi ∧ pth u ≠ P then 1 else 0)

/-- Level cut `k`. -/
def lvl (k : ℕ) : Fin n → Fin n → ℕ := ind (fun v => decide (hgt pth pos w v ≤ k))

/-- Path cut. -/
def side (P : Fin 3) : Fin n → Fin n → ℕ := ind (fun v => decide (pth v = P))

/-- The rectilinear cost. -/
def costF (u v : Fin n) : ℕ :=
  (hgt pth pos w u - hgt pth pos w v) + (hgt pth pos w v - hgt pth pos w u) +
  (if pth u = pth v then 0 else w (pth u) + w (pth v))

lemma inc_split (P : Fin 3) (lo mid hi : ℕ) (h1 : lo ≤ mid) (h2 : mid ≤ hi) (u v : Fin n) :
    inc pth pos P lo hi u v = inc pth pos P lo mid u v + inc pth pos P mid hi u v := by
  unfold inc
  split_ifs <;> omega

lemma inc_empty (P : Fin 3) (lo : ℕ) (u v : Fin n) : inc pth pos P lo lo u v = 0 := by
  unfold inc
  split_ifs <;> omega

lemma inc_full (hpos : ∀ v, pos v ≤ m (pth v)) (P : Fin 3) (u v : Fin n) :
    inc pth pos P 0 (m P + 1) u v = side pth P u v := by
  have hu := hpos u
  have hv := hpos v
  unfold inc side ind
  by_cases hpu : pth u = P <;> by_cases hpv : pth v = P
  · simp [hpu, hpv]
  · rw [hpu] at hu; simp [hpu, hpv]; omega
  · rw [hpv] at hv; simp [hpu, hpv]; omega
  · simp [hpu, hpv]

/-- Right-hand side of the interval bound. -/
def ivR (P : Fin 3) (lo hi : ℕ) (u v : Fin n) : ℕ :=
  inc pth pos P lo hi u v +
      ((if lo = 0 then 0 else vert pth pos P (lo - 1) u v) +
       (if hi = m P + 1 then 0 else vert pth pos P (hi - 1) u v))

lemma ivR_aux (hpos : ∀ v, pos v ≤ m (pth v)) (P : Fin 3) (lo hi : ℕ) (u v : Fin n)
    (hu : pth u = P ∧ lo ≤ pos u ∧ pos u < hi) (hv : ¬ (pth v = P ∧ lo ≤ pos v ∧ pos v < hi)) :
    1 ≤ ivR pth pos m P lo hi u v ∧ 1 ≤ ivR pth pos m P lo hi v u := by
  have hvm := hpos v
  unfold ivR
  by_cases hpv : pth v = P
  · rw [hpv] at hvm
    by_cases hlo : pos v < lo
    · have h0 : lo ≠ 0 := by omega
      have e1 : vert pth pos P (lo - 1) u v = 1 := by
        unfold vert; rw [if_pos]; exact ⟨hu.1, hpv, Or.inr ⟨by omega, by omega⟩⟩
      have e2 : vert pth pos P (lo - 1) v u = 1 := by
        unfold vert; rw [if_pos]; exact ⟨hpv, hu.1, Or.inl ⟨by omega, by omega⟩⟩
      simp only [if_neg h0, e1, e2]; omega
    · have hhi : hi ≤ pos v := by
        by_contra hc; exact hv ⟨hpv, by omega, by omega⟩
      have h0 : hi ≠ m P + 1 := by omega
      have e1 : vert pth pos P (hi - 1) u v = 1 := by
        unfold vert; rw [if_pos]; exact ⟨hu.1, hpv, Or.inl ⟨by omega, by omega⟩⟩
      have e2 : vert pth pos P (hi - 1) v u = 1 := by
        unfold vert; rw [if_pos]; exact ⟨hpv, hu.1, Or.inr ⟨by omega, by omega⟩⟩
      simp only [if_neg h0, e1, e2]; omega
  · have e1 : inc pth pos P lo hi u v ≥ 1 := by
      unfold inc; rw [if_pos ⟨hu.1, hu.2.1, hu.2.2, hpv⟩]; omega
    have e2 : inc pth pos P lo hi v u ≥ 1 := by
      unfold inc; rw [if_pos (show pth u = P ∧ lo ≤ pos u ∧ pos u < hi ∧ pth v ≠ P from
        ⟨hu.1, hu.2.1, hu.2.2, hpv⟩)]; omega
    omega

lemma ind_interval_le (hpos : ∀ v, pos v ≤ m (pth v)) (P : Fin 3) (lo hi : ℕ)
    (u v : Fin n) :
    ind (fun x => decide (pth x = P ∧ lo ≤ pos x ∧ pos x < hi)) u v ≤
      ivR pth pos m P lo hi u v := by
  unfold ind
  split_ifs with hS
  · exact Nat.zero_le _
  · by_cases hu : pth u = P ∧ lo ≤ pos u ∧ pos u < hi
    · have hv : ¬ (pth v = P ∧ lo ≤ pos v ∧ pos v < hi) := by
        intro hv; apply hS; simp only [decide_eq_true hu, decide_eq_true hv]
      exact (ivR_aux pth pos m hpos P lo hi u v hu hv).1
    · have hv : pth v = P ∧ lo ≤ pos v ∧ pos v < hi := by
        by_contra hv; apply hS; simp only [decide_eq_false hu, decide_eq_false hv]
      exact (ivR_aux pth pos m hpos P lo hi v u hv hu).2

variable (a : Fin n) (t : List (Fin n))

lemma cyc_if_zero (c : Prop) [Decidable c] (f : Fin n → Fin n → ℕ) (hf : ¬ c → cyc f a t = 0) :
    cyc (fun u v => if c then 0 else f u v) a t = 0 := by
  by_cases hc : c
  · simp only [hc, if_true]; exact cyc_zero a t
  · simp only [hc, if_false]; exact hf hc

/-- An interval of a path bounded by gaps (or by the path ends) is left by at least two
horizontal tour edges. -/
lemma interval_two (hpos : ∀ v, pos v ≤ m (pth v))
    (hvtx : ∀ P s, s ≤ m P → ∃ v, pth v = P ∧ pos v = s)
    (hall : ∀ v, v ∈ a :: t) (P : Fin 3) (lo hi : ℕ) (hlh : lo < hi) (hhi : hi ≤ m P + 1)
    (hlo0 : lo = 0 ∨ cyc (vert pth pos P (lo - 1)) a t = 0)
    (hhi0 : hi = m P + 1 ∨ cyc (vert pth pos P (hi - 1)) a t = 0) :
    2 ≤ cyc (inc pth pos P lo hi) a t := by
  obtain ⟨u, hu1, hu2⟩ := hvtx P lo (by omega)
  obtain ⟨v, hv1, hv2⟩ := hvtx (P + 1) 0 (Nat.zero_le _)
  have hPne : P + 1 ≠ P := by fin_cases P <;> decide
  have h2 := cyc_ind_ge_two (fun x => decide (pth x = P ∧ lo ≤ pos x ∧ pos x < hi)) a t u v
    (hall u) (hall v) (by simp [hu1, hu2, hv1, hPne]; omega)
  have hle := cyc_mono _ _ (ind_interval_le pth pos m hpos P lo hi) a t
  unfold ivR at hle
  rw [cyc_add, cyc_add] at hle
  have e1 : cyc (fun u v => if lo = 0 then 0 else vert pth pos P (lo - 1) u v) a t = 0 :=
    cyc_if_zero a t _ _ (fun h => hlo0.resolve_left h)
  have e2 : cyc (fun u v => if hi = m P + 1 then 0 else vert pth pos P (hi - 1) u v) a t = 0 :=
    cyc_if_zero a t _ _ (fun h => hhi0.resolve_left h)
  omega

/-- Number of gaps of path `P` below position `t'`. -/
def gaps (P : Fin 3) (t' : ℕ) : ℕ :=
  ∑ s ∈ Finset.range t', if cyc (vert pth pos P s) a t = 0 then 1 else 0

lemma gaps_ind (hpos : ∀ v, pos v ≤ m (pth v))
    (hvtx : ∀ P s, s ≤ m P → ∃ v, pth v = P ∧ pos v = s)
    (hall : ∀ v, v ∈ a :: t) (P : Fin 3) :
    ∀ t', t' ≤ m P → ∃ last, last ≤ t' ∧ (last = 0 ∨ cyc (vert pth pos P (last - 1)) a t = 0) ∧
      (∀ s, last ≤ s → s < t' → cyc (vert pth pos P s) a t ≠ 0) ∧
      2 * gaps pth pos a t P t' ≤ cyc (inc pth pos P 0 last) a t := by
  intro t'
  induction t' with
  | zero =>
    intro _
    refine ⟨0, le_rfl, Or.inl rfl, fun s h1 h2 => by omega, ?_⟩
    simp [gaps]
  | succ t' ih =>
    intro ht
    obtain ⟨last, hl1, hl2, hl3, hl4⟩ := ih (by omega)
    have hg : gaps pth pos a t P (t' + 1) = gaps pth pos a t P t' +
        (if cyc (vert pth pos P t') a t = 0 then 1 else 0) := by
      simp only [gaps, Finset.sum_range_succ]
    by_cases hz : cyc (vert pth pos P t') a t = 0
    · refine ⟨t' + 1, le_rfl, Or.inr (by simpa using hz), fun s h1 h2 => by omega, ?_⟩
      have hsplit : cyc (inc pth pos P 0 (t' + 1)) a t =
          cyc (inc pth pos P 0 last) a t + cyc (inc pth pos P last (t' + 1)) a t := by
        rw [← cyc_add]
        congr 1
        funext u v
        exact inc_split pth pos P 0 last (t' + 1) (Nat.zero_le _) (by omega) u v
      have h2 := interval_two pth pos m a t hpos hvtx hall P last (t' + 1) (by omega) (by omega)
        hl2 (Or.inr (by simpa using hz))
      rw [hg, if_pos hz, hsplit]
      omega
    · refine ⟨last, by omega, hl2, fun s h1 h2 => ?_, ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h | h
        · exact hl3 s h1 h
        · subst h; exact hz
      · rw [hg, if_neg hz]; omega

lemma side_bound (hpos : ∀ v, pos v ≤ m (pth v))
    (hvtx : ∀ P s, s ≤ m P → ∃ v, pth v = P ∧ pos v = s)
    (hall : ∀ v, v ∈ a :: t) (P : Fin 3) :
    2 + 2 * gaps pth pos a t P (m P) ≤ cyc (side pth P) a t := by
  obtain ⟨last, hl1, hl2, _, hl4⟩ := gaps_ind pth pos m a t hpos hvtx hall P (m P) le_rfl
  have hsplit : cyc (inc pth pos P 0 (m P + 1)) a t =
      cyc (inc pth pos P 0 last) a t + cyc (inc pth pos P last (m P + 1)) a t := by
    rw [← cyc_add]
    congr 1
    funext u v
    exact inc_split pth pos P 0 last (m P + 1) (Nat.zero_le _) (by omega) u v
  have h2 := interval_two pth pos m a t hpos hvtx hall P last (m P + 1) (by omega) le_rfl hl2
    (Or.inl rfl)
  have hfull : cyc (inc pth pos P 0 (m P + 1)) a t = cyc (side pth P) a t := by
    congr 1
    funext u v
    exact inc_full pth pos m hpos P u v
  omega

end Gen

end Pool.P0003
end

-- ===== pool module Pool.P0003.Level =====
section

namespace Pool.P0003

open TSPGap

variable {n : ℕ} [NeZero n]

lemma sum_div_range (f : ℕ → ℕ) (m w : ℕ) :
    ∑ k ∈ Finset.range (m * w), f (k / w) = w * ∑ s ∈ Finset.range m, f s := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ, mul_add]
    congr 1
    have : ∀ x ∈ Finset.range w, f ((m * w + x) / w) = f m := by
      intro x hx
      rw [Finset.mem_range] at hx
      congr 1
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hx, zero_add]
    rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, smul_eq_mul]

lemma count_levels (a b L : ℕ) :
    ∑ k ∈ Finset.range L, (if decide (a ≤ k) = decide (b ≤ k) then 0 else 1) =
      (min a L - min b L) + (min b L - min a L) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases ha : a ≤ L <;> by_cases hb : b ≤ L <;> simp [ha, hb] <;> omega

section Gen

variable (pth : Fin n → Fin 3) (pos : Fin n → ℕ) (m w : Fin 3 → ℕ) (L : ℕ)

lemma vert_le_one (P : Fin 3) (s : ℕ) (u v : Fin n) : vert pth pos P s u v ≤ 1 := by
  unfold vert; split_ifs <;> omega

lemma vert_level (hw : ∀ P, 0 < w P) (P : Fin 3) (k : ℕ) (u v : Fin n) :
    vert pth pos P (k / w P) u v ≤ lvl pth pos w k u v := by
  unfold vert lvl ind hgt
  split_ifs with h1 h2
  · obtain ⟨hu, hv, h⟩ := h1
    simp only [hu, hv] at h2
    have hwP := hw P
    exfalso
    rcases h with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · have e1 : pos u * w P ≤ k := (Nat.le_div_iff_mul_le hwP).mp h3
      have e2 : k < pos v * w P := (Nat.div_lt_iff_lt_mul hwP).mp h4
      have : decide (pos u * w P ≤ k) ≠ decide (pos v * w P ≤ k) := by
        simp [e1]; omega
      exact this h2
    · have e1 : pos v * w P ≤ k := (Nat.le_div_iff_mul_le hwP).mp h3
      have e2 : k < pos u * w P := (Nat.div_lt_iff_lt_mul hwP).mp h4
      have : decide (pos u * w P ≤ k) ≠ decide (pos v * w P ≤ k) := by
        simp [e1]; omega
      exact this h2
  · omega
  · omega
  · omega

lemma vert_sum_level (hw : ∀ P, 0 < w P) (k : ℕ) (u v : Fin n) :
    vert pth pos 0 (k / w 0) u v + vert pth pos 1 (k / w 1) u v + vert pth pos 2 (k / w 2) u v ≤
      lvl pth pos w k u v := by
  have h0 := vert_level pth pos w hw 0 k u v
  have h1 := vert_level pth pos w hw 1 k u v
  have h2 := vert_level pth pos w hw 2 k u v
  have hl : lvl pth pos w k u v ≤ 1 := by unfold lvl ind; split_ifs <;> omega
  -- at most one of the three terms is nonzero
  have hx : ∀ P Q : Fin 3, P ≠ Q → vert pth pos P (k / w P) u v = 0 ∨
      vert pth pos Q (k / w Q) u v = 0 := by
    intro P Q hPQ
    unfold vert
    by_cases hP : pth u = P
    · right; rw [if_neg]; rintro ⟨hQ, -⟩; exact hPQ (hP.symm.trans hQ)
    · left; rw [if_neg]; rintro ⟨hQ, -⟩; exact hP hQ
  rcases hx 0 1 (by decide) with a | a <;> rcases hx 0 2 (by decide) with b | b <;>
    rcases hx 1 2 (by decide) with c | c <;> omega

variable (a : Fin n) (t : List (Fin n))

/-- The level lemma: each level is crossed at least four times, unless one of the three base
edges at that level is a gap. -/
lemma level_bound (hw : ∀ P, 0 < w P) (hL : ∀ P, m P * w P = L)
    (hvtx : ∀ P s, s ≤ m P → ∃ v, pth v = P ∧ pos v = s)
    (hall : ∀ v, v ∈ a :: t) (k : ℕ) (hk : k < L) :
    4 ≤ cyc (lvl pth pos w k) a t +
      2 * ((if cyc (vert pth pos 0 (k / w 0)) a t = 0 then 1 else 0) +
           (if cyc (vert pth pos 1 (k / w 1)) a t = 0 then 1 else 0) +
           (if cyc (vert pth pos 2 (k / w 2)) a t = 0 then 1 else 0)) := by
  obtain ⟨u, hu1, hu2⟩ := hvtx 0 0 (Nat.zero_le _)
  obtain ⟨v, hv1, hv2⟩ := hvtx 0 (m 0) le_rfl
  have hge2 : 2 ≤ cyc (lvl pth pos w k) a t := by
    unfold lvl
    apply cyc_ind_ge_two _ a t u v (hall u) (hall v)
    have := hL 0
    simp [hgt, hu1, hu2, hv1, hv2]
    omega
  have hev := cyc_ind_even (fun v => decide (hgt pth pos w v ≤ k)) a t
  have hsum := cyc_mono _ _ (vert_sum_level pth pos w hw k) a t
  rw [cyc_add, cyc_add] at hsum
  change cyc (lvl pth pos w k) a t % 2 = 0 at hev
  split_ifs <;> omega

end Gen

end Pool.P0003
end

-- ===== pool module Pool.P0003.Tour =====
section

namespace Pool.P0003

open TSPGap

variable {n : ℕ} [NeZero n]

section Gen

variable (pth : Fin n → Fin 3) (pos : Fin n → ℕ) (m w : Fin 3 → ℕ) (L : ℕ)

lemma costF_decomp (hpos : ∀ v, pos v ≤ m (pth v)) (hL : ∀ P, m P * w P = L) (u v : Fin n) :
    costF pth pos w u v = ∑ k ∈ Finset.range L, lvl pth pos w k u v +
      (w 0 * side pth 0 u v + w 1 * side pth 1 u v + w 2 * side pth 2 u v) := by
  have hu : hgt pth pos w u ≤ L := by
    unfold hgt; rw [← hL (pth u)]; exact Nat.mul_le_mul_right _ (hpos u)
  have hv : hgt pth pos w v ≤ L := by
    unfold hgt; rw [← hL (pth v)]; exact Nat.mul_le_mul_right _ (hpos v)
  have hc : ∑ k ∈ Finset.range L, lvl pth pos w k u v =
      (hgt pth pos w u - hgt pth pos w v) + (hgt pth pos w v - hgt pth pos w u) := by
    unfold lvl ind
    rw [count_levels, min_eq_left hu, min_eq_left hv]
  rw [hc]
  unfold costF side ind
  congr 1
  dsimp only
  have key : ∀ p q : Fin 3, (if p = q then 0 else w p + w q) =
      ((w 0 * if decide (p = 0) = decide (q = 0) then 0 else 1) +
        w 1 * if decide (p = 1) = decide (q = 1) then 0 else 1) +
      w 2 * if decide (p = 2) = decide (q = 2) then 0 else 1 := by
    intro p q
    fin_cases p <;> fin_cases q <;> simp <;> ring
  exact key (pth u) (pth v)

variable (a : Fin n) (t : List (Fin n))

/-- The tour lower bound for the three-path rectilinear instance. -/
theorem tour_lower (hw : ∀ P, 0 < w P) (hL : ∀ P, m P * w P = L)
    (hpos : ∀ v, pos v ≤ m (pth v))
    (hvtx : ∀ P s, s ≤ m P → ∃ v, pth v = P ∧ pos v = s)
    (hall : ∀ v, v ∈ a :: t) :
    4 * L + 2 * (w 0 + w 1 + w 2) ≤ cyc (costF pth pos w) a t := by
  have hdec : cyc (costF pth pos w) a t = ∑ k ∈ Finset.range L, cyc (lvl pth pos w k) a t +
      (w 0 * cyc (side pth 0) a t + w 1 * cyc (side pth 1) a t + w 2 * cyc (side pth 2) a t) := by
    have : costF pth pos w = fun u v => ∑ k ∈ Finset.range L, lvl pth pos w k u v +
        (w 0 * side pth 0 u v + w 1 * side pth 1 u v + w 2 * side pth 2 u v) := by
      funext u v; exact costF_decomp pth pos m w L hpos hL u v
    rw [this, cyc_add, cyc_sum, cyc_add, cyc_add, cyc_mul, cyc_mul, cyc_mul]
  -- level part
  have hlev := Finset.sum_le_sum (s := Finset.range L) (fun k hk =>
    level_bound pth pos m w L a t hw hL hvtx hall k (Finset.mem_range.mp hk))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_add_distrib] at hlev
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hlev
  have g0 := sum_div_range (fun s => if cyc (vert pth pos 0 s) a t = 0 then 1 else 0) (m 0) (w 0)
  have g1 := sum_div_range (fun s => if cyc (vert pth pos 1 s) a t = 0 then 1 else 0) (m 1) (w 1)
  have g2 := sum_div_range (fun s => if cyc (vert pth pos 2 s) a t = 0 then 1 else 0) (m 2) (w 2)
  rw [hL 0] at g0
  rw [hL 1] at g1
  rw [hL 2] at g2
  rw [g0, g1, g2] at hlev
  -- side part
  have s0 := side_bound pth pos m a t hpos hvtx hall 0
  have s1 := side_bound pth pos m a t hpos hvtx hall 1
  have s2 := side_bound pth pos m a t hpos hvtx hall 2
  unfold gaps at s0 s1 s2
  have t0 := Nat.mul_le_mul_left (w 0) s0
  have t1 := Nat.mul_le_mul_left (w 1) s1
  have t2 := Nat.mul_le_mul_left (w 2) s2
  rw [hdec]
  nlinarith [t0, t1, t2, hlev]

end Gen

end Pool.P0003
end

-- ===== pool module Pool.P0003.LP =====
section

namespace Pool.P0003

open TSPGap

variable {n : ℕ} [NeZero n]

/-- Edge multiplicity of `{u, v}` in the closed walk `a :: t`. -/
def adj (a : Fin n) (t : List (Fin n)) (u v : Fin n) : ℕ :=
  cyc (fun x y => if (x = u ∧ y = v) ∨ (x = v ∧ y = u) then 1 else 0) a t

lemma adj_symm (a : Fin n) (t : List (Fin n)) (u v : Fin n) : adj a t u v = adj a t v u := by
  unfold adj
  congr 1
  funext x y
  congr 1
  apply propext
  tauto

lemma pair_term_eq (S : Fin n → Bool) (x y : Fin n) (hxy : x ≠ y) (u v : Fin n) :
    (if S u = true ∧ S v = false then
        (if (x = u ∧ y = v) ∨ (x = v ∧ y = u) then 1 else 0) else 0) =
      (if v = y then (if u = x then (if S x = true ∧ S y = false then 1 else 0) else 0) else 0) +
      (if v = x then (if u = y then (if S y = true ∧ S x = false then 1 else 0) else 0) else 0) := by
  rcases eq_or_ne u x with h1 | h1
  · subst h1
    rcases eq_or_ne v y with h2 | h2
    · subst h2
      have : v ≠ u := Ne.symm hxy
      simp [this]
    · have h2' : y ≠ v := Ne.symm h2
      rcases eq_or_ne v u with h4 | h4
      · subst h4; simp [hxy]
      · have h4' : u ≠ v := Ne.symm h4
        simp [h2, h2', h4, h4']
  · have h1' : x ≠ u := Ne.symm h1
    rcases eq_or_ne u y with h3 | h3
    · subst h3
      rcases eq_or_ne v x with h4 | h4
      · subst h4; simp [h1, hxy]
      · have h4' : x ≠ v := Ne.symm h4
        simp [h1, h1', h4, h4']
    · have h3' : y ≠ u := Ne.symm h3
      simp [h1, h1', h3, h3']

lemma pair_sum (S : Fin n → Bool) (x y : Fin n) :
    ∑ u : Fin n, ∑ v : Fin n,
      (if S u = true ∧ S v = false then
        (if (x = u ∧ y = v) ∨ (x = v ∧ y = u) then 1 else 0) else 0) = ind S x y := by
  by_cases hxy : x = y
  · subst hxy
    have : ∀ u v : Fin n, (if S u = true ∧ S v = false then
        (if (x = u ∧ x = v) ∨ (x = v ∧ x = u) then 1 else 0) else 0) = 0 := by
      intro u v
      split_ifs with h hc
      · exfalso
        rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> subst h1 <;> subst h2 <;> simp_all
      · rfl
      · rfl
    simp only [this, Finset.sum_const_zero]
    simp [ind]
  · simp only [pair_term_eq S x y hxy, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
    unfold ind
    cases hx : S x <;> cases hy : S y <;> simp

/-- The ordered-pair cut sum of a closed walk's edge multiplicities is its crossing number. -/
lemma cut_adj (S : Fin n → Bool) (a : Fin n) (t : List (Fin n)) :
    ∑ u : Fin n, ∑ v : Fin n, (if S u = true ∧ S v = false then adj a t u v else 0) =
      cyc (ind S) a t := by
  have h1 : ∀ u v : Fin n, (if S u = true ∧ S v = false then adj a t u v else 0) =
      cyc (fun x y => if S u = true ∧ S v = false then
        (if (x = u ∧ y = v) ∨ (x = v ∧ y = u) then 1 else 0) else 0) a t := by
    intro u v
    by_cases h : S u = true ∧ S v = false
    · simp only [h, and_self, if_true]; rfl
    · simp only [h, if_false]; exact (cyc_zero a t).symm
  simp only [h1]
  simp only [← cyc_sum]
  congr 1
  funext x y
  exact pair_sum S x y

end Pool.P0003
end

-- ===== pool module Pool.P0003.Inst =====
section

namespace Pool.P0003

open TSPGap

/-- Path of a vertex: `X = 0..5`, `Y = 6..12`, `Z = 13..19`. -/
def pthI (v : Fin 20) : Fin 3 := if v.val < 6 then 0 else if v.val < 13 then 1 else 2

/-- Position of a vertex along its path. -/
def posI (v : Fin 20) : ℕ := if v.val < 6 then v.val else if v.val < 13 then v.val - 6 else v.val - 13

/-- Number of edges of each path. -/
def mI (P : Fin 3) : ℕ := if P = 0 then 5 else 6

/-- Edge length on each path. -/
def wI (P : Fin 3) : ℕ := if P = 0 then 6 else 5

/-- The cost. -/
def costI : Fin 20 → Fin 20 → ℕ := costF pthI posI wI

def t01 : List (Fin 20) := [1, 2, 3, 4, 5, 12, 11, 10, 9, 8, 7, 6]
def t12 : List (Fin 20) := [7, 8, 9, 10, 11, 12, 19, 18, 17, 16, 15, 14, 13]
def t02 : List (Fin 20) := [1, 2, 3, 4, 5, 19, 18, 17, 16, 15, 14, 13]

def yI (u v : Fin 20) : ℕ := adj 0 t01 u v + adj 6 t12 u v + adj 0 t02 u v

set_option maxHeartbeats 0 in
theorem yI_le : ∀ u v : Fin 20, yI u v ≤ 2 := by decide

set_option maxHeartbeats 0 in
theorem yI_deg : ∀ v : Fin 20, ∑ u : Fin 20, yI v u = 4 := by decide

set_option maxHeartbeats 0 in
theorem cost_y : ∑ u : Fin 20, ∑ v : Fin 20, costI u v * yI u v = 488 := by decide

set_option maxHeartbeats 0 in
theorem costI_pos : ∀ u v : Fin 20, u ≠ v → 0 < costI u v := by decide

set_option maxHeartbeats 0 in
theorem costI_tri : ∀ u v w : Fin 20, costI u w ≤ costI u v + costI v w := by decide

end Pool.P0003
end

-- ===== pool module Pool.P0003.Statement =====
section

/-!
# Statement: a 20-vertex metric instance with subtour-LP gap at least 76/61

Vertices `0..5` form path `X` (positions `0..5`, edge length 6), `6..12` form path `Y`
(positions `0..6`, edge length 5), `13..19` form path `Z` (positions `0..6`, edge length 5).
Every vertex has a height `pos * len ∈ [0, 30]`. The cost of `{u, v}` is the height
difference, plus `len u + len v` when `u` and `v` lie on different paths (a rectilinear version
of the Benoit–Boyd instance with path lengths 5, 6, 6).
-/

namespace Pool.P0003

/-- Number of vertices. -/
abbrev certN : ℕ := 20

/-- Path index of a vertex (`0 = X`, `1 = Y`, `2 = Z`). -/
def pathOf (v : Fin certN) : ℕ := if v.val < 6 then 0 else if v.val < 13 then 1 else 2

/-- Edge length of the path containing the vertex. -/
def lenOf (v : Fin certN) : ℕ := if v.val < 6 then 6 else 5

/-- Height of a vertex: position on its path times the path's edge length. -/
def heightOf (v : Fin certN) : ℕ :=
  if v.val < 6 then 6 * v.val else if v.val < 13 then 5 * (v.val - 6) else 5 * (v.val - 13)

/-- The cost matrix. -/
def certCost (u v : Fin certN) : ℕ :=
  (heightOf u - heightOf v) + (heightOf v - heightOf u) +
    (if pathOf u = pathOf v then 0 else lenOf u + lenOf v)

/-- The claimed gap lower bound (the Benoit–Boyd family value at `n = 20`). -/
def claimedAlpha : ℚ := 76 / 61

end Pool.P0003
end

-- ===== pool module Pool.P0003.Main =====
section

namespace Pool.P0003

open TSPGap

theorem yI_diag : ∀ u : Fin 20, yI u u = 0 := by decide

theorem yI_symm (u v : Fin 20) : yI u v = yI v u := by
  unfold yI; rw [adj_symm 0 t01 u v, adj_symm 6 t12 u v, adj_symm 0 t02 u v]

theorem costI_symm : ∀ u v : Fin 20, costI u v = costI v u := by decide

theorem costI_diag : ∀ u : Fin 20, costI u u = 0 := by decide

theorem metricI : MetricCost costI := ⟨costI_diag, costI_symm, costI_pos, costI_tri⟩

/-- Either a closed walk crosses `S` at least twice, or `S` is constant on it. -/
lemma cyc_or_const {n : ℕ} [NeZero n] (S : Fin n → Bool) (a : Fin n) (t : List (Fin n)) :
    2 ≤ cyc (ind S) a t ∨ ∀ v ∈ a :: t, S v = S a := by
  by_cases h : ∀ v ∈ a :: t, S v = S a
  · exact Or.inr h
  · push_neg at h
    obtain ⟨v, hv, hne⟩ := h
    exact Or.inl (cyc_ind_ge_two S a t v a hv (List.mem_cons_self) hne)

theorem cover01_12 : ∀ v : Fin 20, v ∈ (0 : Fin 20) :: t01 ∨ v ∈ (6 : Fin 20) :: t12 := by decide
theorem cover01_02 : ∀ v : Fin 20, v ∈ (0 : Fin 20) :: t01 ∨ v ∈ (0 : Fin 20) :: t02 := by decide
theorem cover12_02 : ∀ v : Fin 20, v ∈ (6 : Fin 20) :: t12 ∨ v ∈ (0 : Fin 20) :: t02 := by decide

lemma const_mask (mask : ℕ) (hm : mask < 2 ^ 20)
    (h : ∀ v : Fin 20, mask.testBit v.val = mask.testBit 0) :
    mask = 0 ∨ mask = 2 ^ 20 - 1 := by
  have hhi : ∀ i, 20 ≤ i → mask.testBit i = false := by
    intro i hi
    apply Nat.testBit_eq_false_of_lt
    calc mask < 2 ^ 20 := hm
      _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hi
  cases hb : mask.testBit 0
  · left
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.zero_testBit]
    by_cases hi : i < 20
    · have := h ⟨i, hi⟩; simp only at this; rw [this, hb]
    · exact hhi i (by omega)
  · right
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_two_pow_sub_one]
    by_cases hi : i < 20
    · have := h ⟨i, hi⟩; simp only at this; rw [this, hb]; simp [hi]
    · rw [hhi i (by omega)]; simp [hi]

/-- The cut condition for the LP point, in integer form. -/
theorem cutI (mask : ℕ) (hm : mask < 2 ^ 20) (h0 : mask ≠ 0) (hf : mask ≠ 2 ^ 20 - 1) :
    4 ≤ ∑ u : Fin 20, ∑ v : Fin 20,
      (if mask.testBit u.val = true ∧ mask.testBit v.val = false then yI u v else 0) := by
  set S : Fin 20 → Bool := fun v => mask.testBit v.val with hS
  have hsplit : ∀ u v : Fin 20,
      (if mask.testBit u.val = true ∧ mask.testBit v.val = false then yI u v else 0) =
      (if S u = true ∧ S v = false then adj 0 t01 u v else 0) +
      (if S u = true ∧ S v = false then adj 6 t12 u v else 0) +
      (if S u = true ∧ S v = false then adj 0 t02 u v else 0) := by
    intro u v
    simp only [hS]
    split_ifs <;> simp [yI]
  simp only [hsplit, Finset.sum_add_distrib]
  rw [cut_adj, cut_adj, cut_adj]
  have hnc : ¬ ∀ v : Fin 20, S v = S 0 := by
    intro hc
    rcases const_mask mask hm (fun v => hc v) with h | h
    · exact h0 h
    · exact hf h
  rcases cyc_or_const S 0 t01 with h1 | h1 <;> rcases cyc_or_const S 6 t12 with h2 | h2 <;>
    rcases cyc_or_const S 0 t02 with h3 | h3
  · omega
  · omega
  · omega
  · exfalso; apply hnc; intro v
    rcases cover12_02 v with hv | hv
    · rw [h2 v hv, ← h2 13 (by decide), h3 13 (by decide)]
    · exact h3 v hv
  · omega
  · exfalso; apply hnc; intro v
    rcases cover01_02 v with hv | hv
    · exact h1 v hv
    · exact h3 v hv
  · exfalso; apply hnc; intro v
    rcases cover01_12 v with hv | hv
    · exact h1 v hv
    · rw [h2 v hv]; exact h1 6 (by decide)
  · exfalso; apply hnc; intro v
    rcases cover01_12 v with hv | hv
    · exact h1 v hv
    · rw [h2 v hv]; exact h1 6 (by decide)

theorem lpI : LPFeasible (fun u v : Fin 20 => (yI u v : ℚ) / 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    rw [← Finset.sum_div, ← Nat.cast_sum, yI_deg v]
    norm_num
  · intro u v; positivity
  · intro u v
    have := yI_le u v
    rw [div_le_one (by norm_num)]
    exact_mod_cast this
  · intro u v; show (yI u v : ℚ) / 2 = (yI v u : ℚ) / 2; rw [yI_symm]
  · intro u; show (yI u u : ℚ) / 2 = 0; rw [yI_diag]; simp
  · intro mask hmask h0 hfull
    have hc := cutI mask hmask h0 hfull
    have h1 : (∑ u : Fin 20, ∑ v : Fin 20,
          if mask.testBit u.val ∧ ¬ mask.testBit v.val then (yI u v : ℚ) / 2 else 0)
        = ((∑ u : Fin 20, ∑ v : Fin 20,
          (if mask.testBit u.val = true ∧ mask.testBit v.val = false then yI u v else 0) : ℕ)
            : ℚ) / 2 := by
      rw [Nat.cast_sum, Finset.sum_div]
      apply Finset.sum_congr rfl; intro u _
      rw [Nat.cast_sum, Finset.sum_div]
      apply Finset.sum_congr rfl; intro v _
      by_cases h : mask.testBit u.val = true ∧ mask.testBit v.val = false
      · have h' : mask.testBit u.val ∧ ¬ mask.testBit v.val := by simp [h.1, h.2]
        rw [if_pos h', if_pos h]
      · have h' : ¬ (mask.testBit u.val ∧ ¬ mask.testBit v.val) := by
          intro hh; apply h; simpa using hh
        rw [if_neg h', if_neg h]; simp
    rw [h1, le_div_iff₀ (by norm_num)]
    exact_mod_cast (by omega : 2 * 2 ≤ _)

lemma mem_of_isTour {l : List (Fin 20)} (hl : IsTour l) (v : Fin 20) : v ∈ l := by
  obtain ⟨hnd, hlen, _⟩ := hl
  have hcard : l.toFinset.card = Fintype.card (Fin 20) := by
    rw [List.toFinset_card_of_nodup hnd, hlen, Fintype.card_fin]
  have huniv : l.toFinset = Finset.univ := Finset.eq_univ_of_card _ hcard
  have hv : v ∈ l.toFinset := by rw [huniv]; exact Finset.mem_univ v
  exact List.mem_toFinset.mp hv

theorem hvtxI : ∀ P s, s ≤ mI P → ∃ v, pthI v = P ∧ posI v = s := by
  intro P s hs
  fin_cases P
  · simp only [mI] at hs
    refine ⟨⟨s, by simp at hs; omega⟩, ?_, ?_⟩ <;> simp at hs <;>
      simp [pthI, posI, show s < 6 by omega]
  · simp [mI] at hs
    refine ⟨⟨s + 6, by omega⟩, ?_, ?_⟩ <;>
      simp [pthI, posI, show ¬ s + 6 < 6 by omega, show s + 6 < 13 by omega]
  · simp [mI] at hs
    refine ⟨⟨s + 13, by omega⟩, ?_, ?_⟩ <;>
      simp [pthI, posI, show ¬ s + 13 < 6 by omega, show ¬ s + 13 < 13 by omega]

theorem tourI (l : List (Fin 20)) (hl : IsTour l) : 152 ≤ tourCost costI l := by
  have hall := mem_of_isTour hl
  obtain ⟨_, _, hhead⟩ := hl
  match l, hhead with
  | a :: t, hh =>
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    have := tour_lower pthI posI mI wI 30 0 t (by decide) (by decide) (by decide) hvtxI hall
    simpa [cyc, tourCost, costI, wI] using this

theorem gapI : GapLB costI (76 / 61) := by
  refine ⟨fun u v => (yI u v : ℚ) / 2, lpI, 152, tourI, ?_⟩
  have hval : LPValue costI (fun u v => (yI u v : ℚ) / 2) = 122 := by
    unfold LPValue
    have : (∑ u : Fin 20, ∑ v : Fin 20, (costI u v : ℚ) * ((yI u v : ℚ) / 2)) =
        ((∑ u : Fin 20, ∑ v : Fin 20, costI u v * yI u v : ℕ) : ℚ) / 2 := by
      rw [Nat.cast_sum, Finset.sum_div]
      apply Finset.sum_congr rfl; intro u _
      rw [Nat.cast_sum, Finset.sum_div]
      apply Finset.sum_congr rfl; intro v _
      push_cast; ring
    rw [this, cost_y]
    norm_num
  rw [hval]
  norm_num

theorem mainI : GapBound 20 costI (76 / 61) := ⟨by norm_num, by norm_num, metricI, gapI⟩

end Pool.P0003

namespace Pool.P0003

open TSPGap

theorem certCost_eq : certCost = costI := by
  funext u v
  revert u v
  decide

/-- Main claim: the official gap proposition for the instance of `Statement.lean`. -/
theorem main : Pool.Task.Gap certN certCost claimedAlpha := by
  rw [certCost_eq]
  exact mainI

end Pool.P0003
end

namespace TSPGap
variable {n : ℕ} [NeZero n]
-- tables, and all proofs. Keep the interface names `certN`, `certCost`,
-- `claimedAlpha` and `main` intact (the verifier reads them); the shapes of
-- the other `cert*` definitions may be changed freely (or dropped) as long as
-- `certCost : Fin certN → Fin certN → ℕ` and `main` still typecheck.

/-! ## Certificate interface (REPLACE the data, PROVE the theorem) -/

/-- Number of vertices of your instance (the theorem requires `2 ≤ certN ≤ 20`;
only `15 ≤ certN ≤ 20` is evaluated). -/
def certN : ℕ := Pool.P0003.certN

instance : NeZero certN := ⟨by decide⟩

/-- Cost matrix of the instance: a symmetric integer metric — the
shortest-path metric closure of your support graph. Row `i`, column `j`.
The placeholder is the unit triangle on 3 vertices. -/
def certCostM : List (List ℕ) :=
  [[0, 1, 1],
   [1, 0, 1],
   [1, 1, 0]]

/-- The cost function. -/
def certCost : Fin certN → Fin certN → ℕ := Pool.P0003.certCost

/-- LP certificate numerator: the rational point is `x = certY / certD`.
The placeholder puts `x = 1` on every edge of the triangle. -/
def certYM : List (List ℕ) :=
  [[0, 1, 1],
   [1, 0, 1],
   [1, 1, 0]]

/-- The LP numerator as a function. -/
def certY : Fin certN → Fin certN → ℕ := fun u v => matGet certYM u.val v.val

/-- The LP denominator. -/
def certD : ℕ := 1

/-- Held–Karp potential table, one row of `certN` entries per mask in
`[0, 2 ^ certN)`; entries at states never used by the potential inequalities
are set to a large sentinel. The placeholder certifies `OPT_tour ≥ 3` on the
unit triangle. -/
def certWM : List (List ℕ) :=
  [[1000000, 1000000, 1000000],
   [0, 1000000, 1000000],
   [1000000, 1000000, 1000000],
   [1000000, 1, 1000000],
   [1000000, 1000000, 1000000],
   [1000000, 1000000, 1],
   [1000000, 1000000, 1000000],
   [1000000, 2, 2]]

/-- The potential table as a function. -/
def certW : ℕ → Fin certN → ℕ := fun mask j => matGet certWM mask j.val

/-- The certified tour lower bound. -/
def certT : ℕ := 3

/-- The gap lower bound you claim to prove for your instance. The verifier
evaluates this constant against the published literature frontier; it is sound
only because `main` proves `GapBound certN certCost claimedAlpha`. -/
def claimedAlpha : ℚ := Pool.P0003.claimedAlpha

/-- Main theorem: the instance `certCost` on `certN` vertices is a metric
instance in the admitted size range whose subtour-LP integrality gap is at
least `claimedAlpha`. Replace the `sorry` by your certificate assembly
(typically via `gapLB_of_cert` and finite `decide` checks). -/
theorem main : GapBound certN certCost claimedAlpha := by
  exact Pool.P0003.main


end TSPGap
