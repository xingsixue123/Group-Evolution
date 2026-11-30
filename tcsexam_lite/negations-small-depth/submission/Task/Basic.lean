/-
Self-contained statement layer for a theorem in arithmetic complexity:
an explicit polynomial with a small depth-three arithmetic formula but
only exponential-size monotone arithmetic formulas.

The fixed part (everything above the end-of-fixed-part marker line) is
the definition layer the main theorem's statement needs: arithmetic
formulas (`ACirc`) with size, computed polynomial and monotonicity, the
graph polynomial `graphPoly G` on the variable set `Fin n × Bool`,
set-multilinearity, the Boolean function `fG`, the spectral expander
predicate `IsExpander`, balanced rectangles and balanced monotone pairs,
and a random-matching existence statement packaged as the hypothesis
`expanderMatchingProp` (per-degree constants). Fidelity notes live in
`tests/reference/`.
-/

import Mathlib

set_option linter.unusedSectionVars false

namespace NegationsSmallDepth

open Finset

/-! ## Part 1: arithmetic formulas -/

/-- An arithmetic formula on variable set `σ`: variables, real constants,
and `+` / `-` / `×` gates (tree-shaped). -/
inductive ACirc (σ : Type*) where
  | var : σ → ACirc σ
  | const : ℝ → ACirc σ
  | add : ACirc σ → ACirc σ → ACirc σ
  | sub : ACirc σ → ACirc σ → ACirc σ
  | mul : ACirc σ → ACirc σ → ACirc σ

namespace ACirc

/-- The size of a formula: the number of gates, with duplicated
subformulas counted repeatedly. -/
def size {σ : Type*} : ACirc σ → ℕ
  | .var _ => 1
  | .const _ => 1
  | .add l r => l.size + r.size + 1
  | .sub l r => l.size + r.size + 1
  | .mul l r => l.size + r.size + 1

/-- The polynomial computed by a formula. -/
noncomputable def toPoly {σ : Type*} : ACirc σ → MvPolynomial σ ℝ
  | .var s => MvPolynomial.X s
  | .const r => MvPolynomial.C r
  | .add l r => l.toPoly + r.toPoly
  | .sub l r => l.toPoly - r.toPoly
  | .mul l r => l.toPoly * r.toPoly

/-- Monotonicity: no subtraction gate, and every constant is
non-negative. -/
inductive IsMonotone {σ : Type*} : ACirc σ → Prop
  | var (s : σ) : IsMonotone (.var s)
  | const {r : ℝ} (hr : 0 ≤ r) : IsMonotone (.const r)
  | add {l r : ACirc σ} : IsMonotone l → IsMonotone r → IsMonotone (.add l r)
  | mul {l r : ACirc σ} : IsMonotone l → IsMonotone r → IsMonotone (.mul l r)

/-- A monotone formula computes a polynomial with non-negative
coefficients. -/
theorem coeff_nonneg_of_monotone {σ : Type*} [DecidableEq σ] {C : ACirc σ}
    (h : C.IsMonotone) (m : σ →₀ ℕ) : 0 ≤ (C.toPoly).coeff m := by
  induction h generalizing m with
  | var s =>
      simp only [toPoly]
      rw [MvPolynomial.coeff_X]
      split_ifs <;> norm_num
  | const hr =>
      simp only [toPoly]
      rw [MvPolynomial.coeff_C]
      split_ifs
      · exact hr
      · norm_num
  | add _ _ ihl ihr =>
      simp only [toPoly]
      rw [MvPolynomial.coeff_add]
      exact add_nonneg (ihl m) (ihr m)
  | mul _ _ ihl ihr =>
      simp only [toPoly]
      rw [MvPolynomial.coeff_mul]
      exact Finset.sum_nonneg fun x _ => mul_nonneg (ihl x.1) (ihr x.2)

/-- Folding a family of formulas into one sum formula: the computed
polynomial is the sum, and the size is bounded by the sum of the sizes
plus the number of summands and the base constant. -/
theorem sumOver_exists {ι σ : Type*} (s : Finset ι) (f : ι → ACirc σ) :
    ∃ F : ACirc σ, F.toPoly = ∑ i ∈ s, (f i).toPoly ∧
      F.size ≤ (∑ i ∈ s, (f i).size) + s.card + 1 ∧
      ((∀ i ∈ s, (f i).IsMonotone) → F.IsMonotone) := by
  classical
  refine s.induction_on ?_ ?_
  · exact ⟨.const 0, by simp [toPoly], by simp [size], fun _ => IsMonotone.const le_rfl⟩
  · rintro i s hi ⟨F, hF, hsz, hmono⟩
    refine ⟨.add (f i) F, ?_, ?_, ?_⟩
    · simp only [toPoly, hF, Finset.sum_insert hi]
    · simp only [size]
      rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
      omega
    · intro hm
      exact IsMonotone.add (hm i (Finset.mem_insert_self i s))
        (hmono fun j hj => hm j (Finset.mem_insert_of_mem hj))

/-- Folding a family of formulas into one product formula. -/
theorem prodOver_exists {ι σ : Type*} (s : Finset ι) (f : ι → ACirc σ) :
    ∃ F : ACirc σ, F.toPoly = ∏ i ∈ s, (f i).toPoly ∧
      F.size ≤ (∑ i ∈ s, (f i).size) + s.card + 1 ∧
      ((∀ i ∈ s, (f i).IsMonotone) → F.IsMonotone) := by
  classical
  refine s.induction_on ?_ ?_
  · exact ⟨.const 1, by simp [toPoly], by simp [size], fun _ => IsMonotone.const zero_le_one⟩
  · rintro i s hi ⟨F, hF, hsz, hmono⟩
    refine ⟨.mul (f i) F, ?_, ?_, ?_⟩
    · simp only [toPoly, hF, Finset.prod_insert hi]
    · simp only [size]
      rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
      omega
    · intro hm
      exact IsMonotone.mul (hm i (Finset.mem_insert_self i s))
        (hmono fun j hj => hm j (Finset.mem_insert_of_mem hj))

end ACirc

/-! ## Part 2: the graph polynomial and its support -/

/-- The number of edges of `G` with both endpoints in `S` (the edge count
of the induced subgraph `G[S]`), realized by ordered pairs `u < v`. -/
def edgeCount {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) : ℕ :=
  ((Finset.univ : Finset (Fin n × Fin n)).filter fun e =>
    e.1 < e.2 ∧ G.Adj e.1 e.2 ∧ e.1 ∈ S ∧ e.2 ∈ S).card

/-- The support of a Boolean assignment, as a subset of the indices. -/
def suppOf {n : ℕ} (a : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun i => a i = true

/-- The exponent vector of the set-multilinear monomial `∏ᵢ x_{i,aᵢ}`. -/
noncomputable def expVec {n : ℕ} (a : Fin n → Bool) : (Fin n × Bool) →₀ ℕ :=
  ∑ i : Fin n, Finsupp.single (i, a i) 1

/-- The coordinates of `expVec a`: it is `1` exactly at `(i, a i)`. -/
theorem expVec_apply {n : ℕ} (a : Fin n → Bool) (j : Fin n) (b : Bool) :
    expVec a (j, b) = (if a j = b then 1 else 0) := by
  classical
  show (∑ i : Fin n, Finsupp.single (i, a i) 1) (j, b) = _
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single j]
  · rw [Finsupp.single_apply]
    by_cases h : a j = b <;> simp [h, Prod.ext_iff]
  · intro i _ hij
    rw [Finsupp.single_apply,
      if_neg (fun h => hij (congrArg Prod.fst h))]
  · intro h; simp at h

/-- `expVec` is injective: the monomial determines the assignment. -/
theorem expVec_injective {n : ℕ} : Function.Injective (expVec : (Fin n → Bool) → _) := by
  intro a b hab
  funext j
  have ht : expVec a (j, true) = expVec b (j, true) := Finsupp.ext_iff.1 hab _
  rw [expVec_apply, expVec_apply] at ht
  cases ha : a j <;> cases hb : b j <;> simp [ha, hb] at ht ⊢

/-- The monomial with exponent vector `expVec a` is the product
`∏ᵢ X (i, a i)`. -/
theorem monomial_expVec {n : ℕ} (a : Fin n → Bool) :
    MvPolynomial.monomial (expVec a) (1 : ℝ) = ∏ i : Fin n, MvPolynomial.X (i, a i) := by
  classical
  have hmul : ∀ x y : (Fin n × Bool) →₀ ℕ,
      MvPolynomial.monomial (x + y) (1 : ℝ) =
        MvPolynomial.monomial x 1 * MvPolynomial.monomial y 1 := by
    intro x y
    rw [MvPolynomial.monomial_mul, mul_one]
  have h0 : MvPolynomial.monomial (0 : (Fin n × Bool) →₀ ℕ) (1 : ℝ) = 1 := by
    have h : (MvPolynomial.monomial (0 : (Fin n × Bool) →₀ ℕ)) (1 : ℝ) =
        MvPolynomial.C (1 : ℝ) := congrFun MvPolynomial.monomial_zero' _
    rw [h]; exact map_one _
  have key : ∀ s : Finset (Fin n),
      MvPolynomial.monomial (∑ i ∈ s, Finsupp.single (i, a i) 1) (1 : ℝ) =
        ∏ i ∈ s, MvPolynomial.X (i, a i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty, Finset.prod_empty, h0]
    | insert a₀ s hi ih =>
      rw [Finset.sum_insert hi, hmul, ih, Finset.prod_insert hi]
      try rfl
  exact key Finset.univ

/-- The graph polynomial:
`P_G = Σ_{a ∈ {0,1}ⁿ} (e(G[supp a]) − 1)² · ∏ᵢ x_{i,aᵢ}` (the sum inside
the square is the edge count). -/
noncomputable def graphPoly {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    MvPolynomial (Fin n × Bool) ℝ :=
  ∑ a : Fin n → Bool,
    MvPolynomial.monomial (expVec a) (((edgeCount G (suppOf a) : ℝ) - 1) ^ 2)

/-- The Boolean function: `fG a = 1` iff the induced subgraph on the
support of `a` does not have exactly one edge. -/
def fG {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (a : Fin n → Bool) : Bool :=
  decide (edgeCount G (suppOf a) ≠ 1)

/-- Set-multilinearity with respect to the partition into the pairs
`{(i,false), (i,true)}`: every monomial of `P` contains exactly one
variable of each pair, to the first power. -/
def IsSetMultilinear {n : ℕ} (P : MvPolynomial (Fin n × Bool) ℝ) : Prop :=
  ∀ m ∈ P.support, ∀ i : Fin n, m (i, false) + m (i, true) = 1

/-- The graph polynomial is set-multilinear: its support is contained in
the image of `expVec`. -/
theorem graphPoly_isSetMultilinear {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] : IsSetMultilinear (graphPoly G) := by
  classical
  intro m hm i
  have hm' : m ∈ (∑ a : Fin n → Bool, MvPolynomial.monomial (expVec a)
      (((edgeCount G (suppOf a) : ℝ) - 1) ^ 2)).support := hm
  have h1 := MvPolynomial.support_sum
    (s := (Finset.univ : Finset (Fin n → Bool)))
    (f := fun a : Fin n → Bool => MvPolynomial.monomial (expVec a)
      (((edgeCount G (suppOf a) : ℝ) - 1) ^ 2)) hm'
  rw [Finset.mem_biUnion] at h1
  rcases h1 with ⟨a, -, ha⟩
  rw [MvPolynomial.support_monomial] at ha
  split at ha
  · simp at ha
  · rw [Finset.mem_singleton] at ha
    subst ha
    rw [expVec_apply, expVec_apply]
    by_cases h : a i = true <;> simp [h]

/-! ## Part 3: expanders and the packaged matching lemma -/

/-- The adjacency matrix of `G` as a real matrix. -/
def adjMatrix {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if G.Adj i j then 1 else 0

/-- The adjacency matrix is Hermitian (symmetric). -/
theorem adjMatrix_isHermitian {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (adjMatrix G).IsHermitian := by
  classical
  rw [Matrix.IsHermitian.ext_iff]
  intro i j
  show star (if G.Adj j i then (1 : ℝ) else 0) = if G.Adj i j then (1 : ℝ) else 0
  by_cases h : G.Adj i j
  · rw [if_pos h, if_pos (G.adj_symm h)]; simp
  · rw [if_neg h, if_neg (mt G.adj_symm h)]; simp

/-- The spectral expander predicate: `G` is `d`-regular with `2 ≤ d`,
and at most one eigenvalue of the adjacency matrix exceeds `d^{3/4}` in
absolute value (equivalently the second largest absolute eigenvalue is at
most `d^{3/4}`, the largest being `d`). -/
def IsExpander {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (d : ℕ) : Prop :=
  G.IsRegularOfDegree d ∧ 2 ≤ d ∧
    ((Finset.univ.filter fun i =>
      |(adjMatrix_isHermitian G).eigenvalues i| >
        (d : ℝ) ^ ((3 : ℝ) / 4)).card ≤ 1)

/-- An edge of the complete graph on `Fin n`, as an ordered pair
`u < v` (avoids `Sym2` API). -/
def GraphEdge (n : ℕ) := { e : Fin n × Fin n // e.1 < e.2 }

instance (n : ℕ) : Fintype (GraphEdge n) :=
  Subtype.fintype (fun e : Fin n × Fin n => e.1 < e.2)

/-- `M` is an induced matching of `G`: every edge of `M` is an edge of
`G`, distinct edges of `M` share no endpoint, and there is no `G`-edge
between the endpoints of two different matching edges. -/
def IsInducedMatching {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (M : Finset (GraphEdge n)) : Prop :=
  (∀ e ∈ M, G.Adj e.1.1 e.1.2) ∧
  (∀ e₁ ∈ M, ∀ e₂ ∈ M,
    e₁.1.1 = e₂.1.1 ∨ e₁.1.1 = e₂.1.2 ∨ e₁.1.2 = e₂.1.1 ∨ e₁.1.2 = e₂.1.2 →
    e₁ = e₂) ∧
  (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ →
    ¬ G.Adj e₁.1.1 e₂.1.1 ∧ ¬ G.Adj e₁.1.1 e₂.1.2 ∧
    ¬ G.Adj e₁.1.2 e₂.1.1 ∧ ¬ G.Adj e₁.1.2 e₂.1.2)

/-- The number of matching edges crossing the cut `(Y, Yᶜ)`. -/
def crossingCount {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (M : Finset (GraphEdge n)) (Y : Finset (Fin n)) : ℕ :=
  (M.filter fun e =>
    (e.1.1 ∈ Y ∧ e.1.2 ∉ Y) ∨ (e.1.1 ∉ Y ∧ e.1.2 ∈ Y)).card

/-- The random-matching existence lemma, packaged as a hypothesis: for
every degree `d ≥ 2` there are constants `α, γ > 0` such that on every
`n`-vertex `d`-regular expander there is a probability weight on edge
sets which is supported on induced matchings of size `⌈αn⌉`, and for
every balanced partition `Y ⊔ Z = [n]` the mass of the event "at most
`γ⌈αn⌉` crossing edges" is at most `exp(−γ⌈αn⌉)`. The constants are
per-degree. -/
def expanderMatchingProp : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ α γ : ℝ, 0 < α ∧ α ≤ 1 ∧ 0 < γ ∧ γ ≤ 1 ∧
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], IsExpander G d →
      ∃ μ : Finset (GraphEdge n) → ℝ,
        (∀ M, 0 ≤ μ M) ∧
        (∑ M : Finset (GraphEdge n), μ M) = 1 ∧
        (∀ M, μ M ≠ 0 → IsInducedMatching G M ∧ M.card = ⌈α * n⌉₊) ∧
        ∀ Y Z : Finset (Fin n), Disjoint Y Z → Y ∪ Z = Finset.univ →
          n ≤ 3 * Y.card → 3 * Y.card < 2 * n →
          n ≤ 3 * Z.card → 3 * Z.card < 2 * n →
          (∑ M : Finset (GraphEdge n),
            if (crossingCount G M Y : ℝ) ≤ γ * ⌈α * n⌉₊ then μ M else 0) ≤
            Real.exp (-γ * ⌈α * n⌉₊)

/-! ## Part 4: balanced rectangles -/

/-- A balanced rectangle over the index set `[n]`: a partition
`Y ⊔ Z = [n]` with both sides in `[n/3, 2n/3)`, and families `𝒴 ⊆ P(Y)`,
`𝒵 ⊆ P(Z)`; its elements are the unions `S ∪ T`. -/
structure BalancedRectangle (n : ℕ) where
  Y : Finset (Fin n)
  Z : Finset (Fin n)
  disj : Disjoint Y Z
  cover : Y ∪ Z = Finset.univ
  balY : n ≤ 3 * Y.card ∧ 3 * Y.card < 2 * n
  balZ : n ≤ 3 * Z.card ∧ 3 * Z.card < 2 * n
  memLeft : Finset (Finset (Fin n))
  memRight : Finset (Finset (Fin n))
  memLeftSub : ∀ S ∈ memLeft, S ⊆ Y
  memRightSub : ∀ T ∈ memRight, T ⊆ Z

/-- The set family carried by a rectangle: `{S ∪ T : S ∈ 𝒴, T ∈ 𝒵}`. -/
def BalancedRectangle.mem {n : ℕ} (R : BalancedRectangle n) :
    Finset (Finset (Fin n)) :=
  (R.memLeft ×ˢ R.memRight).image fun p => p.1 ∪ p.2

/-! ## Part 5: balanced monotone pairs -/

/-- A balanced monotone pair of polynomials: `g` and `h` have
non-negative coefficients and depend on the variables of two sides of a
partition of the index set `[n]` whose part counts are balanced
(`|Y|, |Z| ∈ [n/3, 2n/3)`); the variables over part `i` are
`{(i,false), (i,true)}`. -/
structure BalancedPair (n : ℕ) where
  g : MvPolynomial (Fin n × Bool) ℝ
  h : MvPolynomial (Fin n × Bool) ℝ
  gMono : ∀ m, 0 ≤ g.coeff m
  hMono : ∀ m, 0 ≤ h.coeff m
  Y : Finset (Fin n)
  Z : Finset (Fin n)
  disj : Disjoint Y Z
  cover : Y ∪ Z = Finset.univ
  balY : n ≤ 3 * Y.card ∧ 3 * Y.card < 2 * n
  balZ : n ≤ 3 * Z.card ∧ 3 * Z.card < 2 * n
  gVars : ∀ m ∈ g.support, ∀ s : Fin n × Bool, m s ≠ 0 → s.1 ∈ Y
  hVars : ∀ m ∈ h.support, ∀ s : Fin n × Bool, m s ≠ 0 → s.1 ∈ Z

-- END OF FIXED PART — auxiliary definitions and lemmas may be added below,

section

/-- The statement of the official slot `negations_small_depth_separation`, verbatim (with the section variables it uses and its hypotheses as `∀` binders). A claim PR proves this proposition. -/
def _root_.Pool.Task.Main : Prop :=
  ∀ (hmatch : expanderMatchingProp),
    ∀ d : ℕ, 2 ≤ d → ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ (n : ℕ) (hN : N₀ ≤ n) (G : SimpleGraph (Fin n))
      [DecidableRel G.Adj], IsExpander G d →
      (∃ F : ACirc (Fin n × Bool), F.toPoly = graphPoly G ∧
          (F.size : ℝ) ≤ 35 * ((edgeCount G Finset.univ : ℝ) + 1) ^ 2 * n) ∧
      ∀ M : ACirc (Fin n × Bool), M.IsMonotone → M.toPoly = graphPoly G →
        (2 : ℝ) ^ (c * n) ≤ M.size

end

end NegationsSmallDepth

-- ===== pool module Pool.P0002.KW =====
section

namespace Pool.P0002

open NegationsSmallDepth Finset

variable {n : ℕ}

/-- Decidable equality on `GraphEdge n` (used locally only). -/
@[reducible] def graphEdgeDecEq (n : ℕ) : DecidableEq (GraphEdge n) :=
  inferInstanceAs (DecidableEq {e : Fin n × Fin n // e.1 < e.2})

attribute [local instance] graphEdgeDecEq

/-- Mixing two sets along `Y`: the `Y`-part of `S` with the non-`Y`-part of `S'`. -/
def mixS (Y S S' : Finset (Fin n)) : Finset (Fin n) := (S ∩ Y) ∪ (S' \ Y)

/-- A set family (as a predicate) is a combinatorial rectangle w.r.t. the partition `(Y, Yᶜ)`. -/
def MixClosed (Y : Finset (Fin n)) (R : Finset (Fin n) → Prop) : Prop :=
  ∀ S S', R S → R S' → R (mixS Y S S')

/-- Number of edges of `M` inside `S`. -/
def eM (M : Finset (GraphEdge n)) (S : Finset (Fin n)) : ℕ :=
  (M.filter fun e => e.1.1 ∈ S ∧ e.1.2 ∈ S).card

/-- The vertices covered by `M`. -/
def verts (M : Finset (GraphEdge n)) : Finset (Fin n) :=
  M.biUnion fun e => {e.1.1, e.1.2}

/-- Subsets of `V(M)` containing no edge of `M`. -/
def DM (M : Finset (GraphEdge n)) : Finset (Finset (Fin n)) :=
  (verts M).powerset.filter fun S => eM M S = 0

/-- Number of edges of `M` crossing `(Y, Yᶜ)` (same body as `crossingCount`). -/
def cross (M : Finset (GraphEdge n)) (Y : Finset (Fin n)) : ℕ :=
  (M.filter fun e => (e.1.1 ∈ Y ∧ e.1.2 ∉ Y) ∨ (e.1.1 ∉ Y ∧ e.1.2 ∈ Y)).card

/-- Edges of `M` are pairwise vertex-disjoint. -/
def VDisj (M : Finset (GraphEdge n)) : Prop :=
  ∀ e₁ ∈ M, ∀ e₂ ∈ M,
    e₁.1.1 = e₂.1.1 ∨ e₁.1.1 = e₂.1.2 ∨ e₁.1.2 = e₂.1.1 ∨ e₁.1.2 = e₂.1.2 → e₁ = e₂

theorem crossingCount_eq_cross {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (M : Finset (GraphEdge n)) (Y : Finset (Fin n)) : crossingCount G M Y = cross M Y := rfl

theorem mem_DM {M : Finset (GraphEdge n)} {S : Finset (Fin n)} :
    S ∈ DM M ↔ S ⊆ verts M ∧ eM M S = 0 := by
  simp [DM]

theorem mem_verts {M : Finset (GraphEdge n)} {x : Fin n} :
    x ∈ verts M ↔ ∃ e ∈ M, x = e.1.1 ∨ x = e.1.2 := by
  simp [verts]

theorem VDisj.mono {M M' : Finset (GraphEdge n)} (h : VDisj M) (hs : M' ⊆ M) : VDisj M' :=
  fun e₁ h₁ e₂ h₂ => h e₁ (hs h₁) e₂ (hs h₂)

/-! ### Facts about `insert e M'` -/

section Insert

/- The `insert` lemmas take an arbitrary `DecidableEq (GraphEdge n)` instance, so that they also
apply downstream under `classical`. -/
variable [DecidableEq (GraphEdge n)] {M' : Finset (GraphEdge n)} {e : GraphEdge n}

theorem eM_insert (he : e ∉ M') (S : Finset (Fin n)) :
    eM (insert e M') S = eM M' S + if e.1.1 ∈ S ∧ e.1.2 ∈ S then 1 else 0 := by
  unfold eM
  rw [filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp [he])]
  · simp

theorem eM_insert_vertex {w : Fin n} (hw : w ∉ verts M') (S : Finset (Fin n)) :
    eM M' (insert w S) = eM M' S := by
  unfold eM
  congr 1
  apply filter_congr
  intro e' he'
  have h1 : e'.1.1 ≠ w := fun h => hw (mem_verts.2 ⟨e', he', Or.inl h.symm⟩)
  have h2 : e'.1.2 ≠ w := fun h => hw (mem_verts.2 ⟨e', he', Or.inr h.symm⟩)
  simp [mem_insert, h1, h2]

theorem eM_erase_vertex {w : Fin n} (hw : w ∉ verts M') (S : Finset (Fin n)) :
    eM M' (S.erase w) = eM M' S := by
  unfold eM
  congr 1
  apply filter_congr
  intro e' he'
  have h1 : e'.1.1 ≠ w := fun h => hw (mem_verts.2 ⟨e', he', Or.inl h.symm⟩)
  have h2 : e'.1.2 ≠ w := fun h => hw (mem_verts.2 ⟨e', he', Or.inr h.symm⟩)
  simp [mem_erase, h1, h2]

theorem verts_insert : verts (insert e M') = insert e.1.1 (insert e.1.2 (verts M')) := by
  ext x; simp [verts]

theorem notMem_verts_of_VDisj (hd : VDisj (insert e M')) (he : e ∉ M') :
    e.1.1 ∉ verts M' ∧ e.1.2 ∉ verts M' := by
  constructor <;> intro hx <;> obtain ⟨e', he', h⟩ := mem_verts.1 hx <;>
  · have := hd e (mem_insert_self _ _) e' (mem_insert_of_mem he') (by tauto)
    subst this; exact he he'

end Insert

/-! ### The counting decomposition along one edge -/

section Decomp

variable {M' : Finset (GraphEdge n)}

/-- Abstract data of one removed edge `{u, v}`. -/
structure EdgeData (M M' : Finset (GraphEdge n)) (u v : Fin n) : Prop where
  ne : u ≠ v
  hu : u ∉ verts M'
  hv : v ∉ verts M'
  hverts : verts M = insert u (insert v (verts M'))
  heM : ∀ S, eM M S = eM M' S + if u ∈ S ∧ v ∈ S then 1 else 0

theorem EdgeData.symm {M : Finset (GraphEdge n)} {u v : Fin n} (h : EdgeData M M' u v) :
    EdgeData M M' v u where
  ne := h.ne.symm
  hu := h.hv
  hv := h.hu
  hverts := by rw [h.hverts, insert_comm]
  heM S := by rw [h.heM S]; simp only [and_comm]

theorem EdgeData.of_insert [DecidableEq (GraphEdge n)] {e : GraphEdge n}
    (hd : VDisj (insert e M')) (he : e ∉ M') :
    EdgeData (insert e M') M' e.1.1 e.1.2 where
  ne := ne_of_lt e.2
  hu := (notMem_verts_of_VDisj hd he).1
  hv := (notMem_verts_of_VDisj hd he).2
  hverts := verts_insert
  heM S := eM_insert he S

variable {M : Finset (GraphEdge n)} {u v : Fin n}

theorem EdgeData.mem_DM_insert (h : EdgeData M M' u v) {S : Finset (Fin n)} (hS : S ∈ DM M') :
    insert u S ∈ DM M := by
  rw [mem_DM] at hS ⊢
  have hvS : v ∉ S := fun hv => h.hv (hS.1 hv)
  refine ⟨?_, ?_⟩
  · rw [h.hverts]; exact insert_subset_insert _ (hS.1.trans (subset_insert _ _))
  · rw [h.heM, eM_insert_vertex h.hu, hS.2]
    simp [hvS, Ne.symm h.ne]

theorem EdgeData.mem_DM_self (h : EdgeData M M' u v) {S : Finset (Fin n)} (hS : S ∈ DM M') :
    S ∈ DM M := by
  rw [mem_DM] at hS ⊢
  have hvS : v ∉ S := fun hv => h.hv (hS.1 hv)
  refine ⟨?_, ?_⟩
  · rw [h.hverts]; exact hS.1.trans ((subset_insert _ _).trans (subset_insert _ _))
  · rw [h.heM, hS.2]; simp [hvS]

/-- The fibre `u ∈ S` of `DM M ∩ R` is in bijection with `DM M' ∩ R(insert u ·)`. -/
theorem EdgeData.card_fiber (h : EdgeData M M' u v) (R : Finset (Fin n) → Prop)
    [DecidablePred R] :
    ((DM M).filter fun S => R S ∧ u ∈ S).card = ((DM M').filter fun S => R (insert u S)).card := by
  apply card_nbij' (fun S => S.erase u) (fun S => insert u S)
  · intro S hS
    simp only [coe_filter, Set.mem_ofPred_eq] at hS ⊢
    obtain ⟨hSD, hR, huS⟩ := hS
    rw [mem_DM] at hSD
    have hvS : v ∉ S := by
      intro hvS
      have := h.heM S
      rw [hSD.2] at this
      simp [huS, hvS] at this
    refine ⟨?_, by rwa [insert_erase huS]⟩
    rw [mem_DM]
    refine ⟨?_, ?_⟩
    · intro x hx
      have hxS := mem_of_mem_erase hx
      have hxu := ne_of_mem_erase hx
      have := hSD.1 hxS
      rw [h.hverts, mem_insert, mem_insert] at this
      rcases this with h1 | h1 | h1
      · exact absurd h1 hxu
      · subst h1; exact absurd hxS hvS
      · exact h1
    · rw [eM_erase_vertex h.hu]
      have := h.heM S
      rw [hSD.2] at this
      omega
  · intro S hS
    simp only [coe_filter, Set.mem_ofPred_eq] at hS ⊢
    exact ⟨h.mem_DM_insert hS.1, hS.2, mem_insert_self _ _⟩
  · intro S hS
    simp only [coe_filter, Set.mem_ofPred_eq] at hS
    exact insert_erase hS.2.2
  · intro S hS
    simp only [coe_filter, Set.mem_ofPred_eq] at hS
    have : u ∉ S := fun hu => h.hu ((mem_DM.1 hS.1).1 hu)
    exact erase_insert this

/-- The fibre `u, v ∉ S` of `DM M ∩ R` is `DM M' ∩ R`. -/
theorem EdgeData.filter_fiber_none (h : EdgeData M M' u v) (R : Finset (Fin n) → Prop)
    [DecidablePred R] :
    ((DM M).filter fun S => R S ∧ u ∉ S ∧ v ∉ S) = (DM M').filter R := by
  ext S
  simp only [mem_filter]
  constructor
  · rintro ⟨hSD, hR, huS, hvS⟩
    refine ⟨?_, hR⟩
    rw [mem_DM] at hSD ⊢
    refine ⟨?_, ?_⟩
    · intro x hx
      have := hSD.1 hx
      rw [h.hverts, mem_insert, mem_insert] at this
      rcases this with h1 | h1 | h1
      · subst h1; exact absurd hx huS
      · subst h1; exact absurd hx hvS
      · exact h1
    · have := h.heM S
      rw [hSD.2] at this
      omega
  · rintro ⟨hSD, hR⟩
    have huS : u ∉ S := fun hu => h.hu ((mem_DM.1 hSD).1 hu)
    have hvS : v ∉ S := fun hv => h.hv ((mem_DM.1 hSD).1 hv)
    exact ⟨h.mem_DM_self hSD, hR, huS, hvS⟩

/-- The decomposition: `|DM M ∩ R| = |DM M' ∩ R| + |DM M' ∩ R(u+·)| + |DM M' ∩ R(v+·)|`. -/
theorem EdgeData.card_decomp (h : EdgeData M M' u v) (R : Finset (Fin n) → Prop)
    [DecidablePred R] :
    ((DM M).filter R).card = ((DM M').filter R).card +
      ((DM M').filter fun S => R (insert u S)).card +
      ((DM M').filter fun S => R (insert v S)).card := by
  have huv : ∀ S ∈ DM M, ¬ (u ∈ S ∧ v ∈ S) := by
    intro S hS huv
    have := h.heM S
    rw [(mem_DM.1 hS).2, if_pos huv] at this
    omega
  rw [← h.card_fiber R, ← h.symm.card_fiber R, ← h.filter_fiber_none R]
  rw [← card_filter_add_card_filter_not (p := fun S => u ∈ S)]
  rw [filter_filter, filter_filter]
  rw [← card_filter_add_card_filter_not (s := (DM M).filter fun S => R S ∧ ¬ u ∈ S)
    (p := fun S => v ∈ S)]
  rw [filter_filter, filter_filter]
  have e1 : ((DM M).filter fun S => (R S ∧ ¬u ∈ S) ∧ v ∈ S) =
      ((DM M).filter fun S => R S ∧ v ∈ S) := by
    apply filter_congr
    intro S hS
    constructor
    · rintro ⟨⟨hR, _⟩, hv⟩; exact ⟨hR, hv⟩
    · rintro ⟨hR, hv⟩; exact ⟨⟨hR, fun hu => huv S hS ⟨hu, hv⟩⟩, hv⟩
  have e2 : ((DM M).filter fun S => (R S ∧ ¬u ∈ S) ∧ ¬ v ∈ S) =
      ((DM M).filter fun S => R S ∧ u ∉ S ∧ v ∉ S) := by
    apply filter_congr
    intro S _
    tauto
  rw [e1, e2]
  omega

end Decomp

/-! ### Mixing identities -/

theorem mixS_insert_insert (Y S S' : Finset (Fin n)) (w : Fin n) :
    mixS Y (insert w S) (insert w S') = insert w (mixS Y S S') := by
  ext x; simp only [mixS, mem_union, mem_inter, mem_sdiff, mem_insert]
  by_cases hx : x = w
  · subst hx; tauto
  · simp [hx]

theorem mixS_insert_left_in {Y : Finset (Fin n)} {w : Fin n} (hw : w ∈ Y) (S S' : Finset (Fin n)) :
    mixS Y (insert w S) S' = insert w (mixS Y S S') := by
  ext x; simp only [mixS, mem_union, mem_inter, mem_sdiff, mem_insert]
  by_cases hx : x = w
  · subst hx; tauto
  · simp [hx]

theorem mixS_insert_right_in {Y : Finset (Fin n)} {w : Fin n} (hw : w ∈ Y) (S S' : Finset (Fin n)) :
    mixS Y S (insert w S') = mixS Y S S' := by
  ext x; simp only [mixS, mem_union, mem_inter, mem_sdiff, mem_insert]
  by_cases hx : x = w
  · subst hx; tauto
  · simp [hx]

theorem mixS_insert_left_out {Y : Finset (Fin n)} {w : Fin n} (hw : w ∉ Y) (S S' : Finset (Fin n)) :
    mixS Y (insert w S) S' = mixS Y S S' := by
  ext x; simp only [mixS, mem_union, mem_inter, mem_sdiff, mem_insert]
  by_cases hx : x = w
  · subst hx; tauto
  · simp [hx]

theorem mixS_insert_right_out {Y : Finset (Fin n)} {w : Fin n} (hw : w ∉ Y) (S S' : Finset (Fin n)) :
    mixS Y S (insert w S') = insert w (mixS Y S S') := by
  ext x; simp only [mixS, mem_union, mem_inter, mem_sdiff, mem_insert]
  by_cases hx : x = w
  · subst hx; tauto
  · simp [hx]

theorem MixClosed.slice {Y : Finset (Fin n)} {R : Finset (Fin n) → Prop} (hR : MixClosed Y R)
    (w : Fin n) : MixClosed Y fun S => R (insert w S) := by
  intro S S' h1 h2
  have := hR _ _ h1 h2
  rwa [mixS_insert_insert] at this

/-- `R ∪ R(w+·)` is still a rectangle, for any `w` (both when `w ∈ Y` and `w ∉ Y`). -/
theorem MixClosed.union_slice {Y : Finset (Fin n)} {R : Finset (Fin n) → Prop} (hR : MixClosed Y R)
    (w : Fin n) : MixClosed Y fun S => R S ∨ R (insert w S) := by
  intro S S' h1 h2
  by_cases hw : w ∈ Y
  · rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact Or.inl (hR _ _ h1 h2)
    · left; have := hR _ _ h1 h2; rwa [mixS_insert_right_in hw] at this
    · right; have := hR _ _ h1 h2; rwa [mixS_insert_left_in hw] at this
    · right; have := hR _ _ h1 h2; rwa [mixS_insert_insert] at this
  · rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact Or.inl (hR _ _ h1 h2)
    · right; have := hR _ _ h1 h2; rwa [mixS_insert_right_out hw] at this
    · left; have := hR _ _ h1 h2; rwa [mixS_insert_left_out hw] at this
    · right; have := hR _ _ h1 h2; rwa [mixS_insert_insert] at this

/-! ### Kaibel–Weltge -/

/-- Counting step for a crossing edge (pure finset combinatorics). -/
theorem card_three_le (D : Finset (Finset (Fin n))) (A B C : Finset (Fin n) → Prop)
    [DecidablePred A] [DecidablePred B] [DecidablePred C]
    (hBC : ∀ S ∈ D, ¬ (B S ∧ C S)) :
    (D.filter A).card + (D.filter B).card + (D.filter C).card ≤
      (D.filter fun S => A S ∨ B S).card + (D.filter fun S => A S ∨ C S).card := by
  have h1 := card_union_add_card_inter (D.filter A) (D.filter B)
  rw [← filter_or, ← filter_and] at h1
  have h2 : (D.filter fun S => A S ∧ B S).card + (D.filter C).card ≤
      (D.filter fun S => A S ∨ C S).card := by
    rw [← card_union_of_disjoint]
    · apply card_le_card
      intro S hS
      simp only [mem_union, mem_filter] at hS ⊢
      tauto
    · rw [disjoint_left]
      intro S h1 h2
      simp only [mem_filter] at h1 h2
      exact hBC S h1.1 ⟨h1.2.2, h2.2⟩
  omega

theorem cross_insert [DecidableEq (GraphEdge n)] {M' : Finset (GraphEdge n)} {e : GraphEdge n} (he : e ∉ M')
    (Y : Finset (Fin n)) :
    cross (insert e M') Y = cross M' Y +
      if (e.1.1 ∈ Y ∧ e.1.2 ∉ Y) ∨ (e.1.1 ∉ Y ∧ e.1.2 ∈ Y) then 1 else 0 := by
  unfold cross
  rw [filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp [he])]
  · simp

/-- One crossing-edge step of Kaibel–Weltge, with `u ∈ Y`, `v ∉ Y`. -/
theorem kw_cross_step {M M' : Finset (GraphEdge n)} {u v : Fin n} (h : EdgeData M M' u v)
    {Y : Finset (Fin n)} (hu : u ∈ Y) (hv : v ∉ Y) (R : Finset (Fin n) → Prop)
    [DecidablePred R] (hR : MixClosed Y R) (havoid : ∀ S ⊆ verts M, R S → eM M S ≠ 1) :
    ((DM M).filter R).card ≤ ((DM M').filter fun S => R S ∨ R (insert u S)).card +
      ((DM M').filter fun S => R S ∨ R (insert v S)).card := by
  rw [h.card_decomp R]
  apply card_three_le
  rintro S hS ⟨h1, h2⟩
  have hm := hR _ _ h1 h2
  rw [mixS_insert_left_in hu, mixS_insert_right_out hv] at hm
  have hS' := mem_DM.1 hS
  have huS : u ∉ S := fun hx => h.hu (hS'.1 hx)
  have hvS : v ∉ S := fun hx => h.hv (hS'.1 hx)
  have hmix : mixS Y S S = S := by ext x; simp only [mixS, mem_union, mem_inter, mem_sdiff]; tauto
  rw [hmix] at hm
  refine havoid _ ?_ hm ?_
  · rw [h.hverts]; exact insert_subset_insert _ (insert_subset_insert _ hS'.1)
  · rw [h.heM, eM_insert_vertex h.hu, eM_insert_vertex h.hv, hS'.2]
    simp

/-- Avoidance passes to the slices. -/
theorem avoid_slice {M M' : Finset (GraphEdge n)} {u v : Fin n} (h : EdgeData M M' u v)
    (R : Finset (Fin n) → Prop) (havoid : ∀ S ⊆ verts M, R S → eM M S ≠ 1) :
    (∀ S ⊆ verts M', R S → eM M' S ≠ 1) ∧
    (∀ S ⊆ verts M', R (insert u S) → eM M' S ≠ 1) ∧
    (∀ S ⊆ verts M', R (insert v S) → eM M' S ≠ 1) := by
  have sub : verts M' ⊆ verts M := by
    rw [h.hverts]; exact (subset_insert _ _).trans (subset_insert _ _)
  refine ⟨fun S hS hR => ?_, fun S hS hR => ?_, fun S hS hR => ?_⟩
  · have hvS : v ∉ S := fun hx => h.hv (hS hx)
    have := havoid S (hS.trans sub) hR
    rwa [h.heM, if_neg (by tauto), add_zero] at this
  · have hvS : v ∉ S := fun hx => h.hv (hS hx)
    have hsub : insert u S ⊆ verts M := by
      rw [h.hverts]; exact insert_subset_insert _ (hS.trans (subset_insert _ _))
    have := havoid (insert u S) hsub hR
    rwa [h.heM, eM_insert_vertex h.hu, if_neg (by simp [hvS, Ne.symm h.ne]), add_zero] at this
  · have huS : u ∉ S := fun hx => h.hu (hS hx)
    have hsub : insert v S ⊆ verts M := by
      rw [h.hverts, insert_comm]; exact insert_subset_insert _ (hS.trans (subset_insert _ _))
    have := havoid (insert v S) hsub hR
    rwa [h.heM, eM_insert_vertex h.hv, if_neg (by simp [huS, h.ne]), add_zero] at this

theorem avoid_union {M' : Finset (GraphEdge n)} {R R' : Finset (Fin n) → Prop}
    (h1 : ∀ S ⊆ verts M', R S → eM M' S ≠ 1) (h2 : ∀ S ⊆ verts M', R' S → eM M' S ≠ 1) :
    ∀ S ⊆ verts M', (R S ∨ R' S) → eM M' S ≠ 1 := by
  rintro S hS (h | h)
  · exact h1 S hS h
  · exact h2 S hS h

/-- **Kaibel–Weltge.** A rectangle avoiding "exactly one `M`-edge" contains at most
`2^cr · 3^(|M| - cr)` of the `3^|M|` edge-free subsets of `V(M)`. -/
theorem kaibel_weltge (Y : Finset (Fin n)) (M : Finset (GraphEdge n)) (hM : VDisj M)
    (R : Finset (Fin n) → Prop) [DecidablePred R] (hR : MixClosed Y R)
    (havoid : ∀ S ⊆ verts M, R S → eM M S ≠ 1) :
    ((DM M).filter R).card * 3 ^ cross M Y ≤ 2 ^ cross M Y * 3 ^ M.card := by
  classical
  induction M using Finset.induction_on generalizing R with
  | empty =>
    have : DM (∅ : Finset (GraphEdge n)) ⊆ {∅} := by
      intro S hS
      rw [mem_DM] at hS
      have : verts (∅ : Finset (GraphEdge n)) = ∅ := by simp [verts]
      rw [this, subset_empty] at hS
      simp [hS.1]
    have hc : ((DM (∅ : Finset (GraphEdge n))).filter R).card ≤ 1 :=
      (card_le_card ((filter_subset _ _).trans this)).trans (by simp)
    simp only [cross, filter_empty, card_empty, pow_zero, mul_one]
    exact hc
  | insert e M' he ih =>
    have hM' : VDisj M' := hM.mono (subset_insert _ _)
    have hed := EdgeData.of_insert hM he
    have hav := avoid_slice hed R havoid
    rw [cross_insert he, card_insert_of_notMem he]
    split_ifs with hc
    · -- crossing edge
      have key : ((DM (insert e M')).filter R).card ≤
          ((DM M').filter fun S => R S ∨ R (insert e.1.1 S)).card +
          ((DM M').filter fun S => R S ∨ R (insert e.1.2 S)).card := by
        rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact kw_cross_step hed h1 h2 R hR havoid
        · have := kw_cross_step hed.symm h2 h1 R hR havoid
          omega
      have i1 := ih hM' (fun S => R S ∨ R (insert e.1.1 S)) (hR.union_slice _)
        (avoid_union hav.1 hav.2.1)
      have i2 := ih hM' (fun S => R S ∨ R (insert e.1.2 S)) (hR.union_slice _)
        (avoid_union hav.1 hav.2.2)
      rw [pow_succ, pow_succ, pow_succ]
      have k2 := Nat.mul_le_mul_right (3 ^ cross M' Y * 3) key
      nlinarith
    · -- non-crossing edge
      rw [hed.card_decomp R]
      have i1 := ih hM' R hR hav.1
      have i2 := ih hM' (fun S => R (insert e.1.1 S)) (hR.slice _) hav.2.1
      have i3 := ih hM' (fun S => R (insert e.1.2 S)) (hR.slice _) hav.2.2
      rw [add_zero, pow_succ]
      nlinarith

/-- `|DM M| = 3^|M|`. -/
theorem card_DM (M : Finset (GraphEdge n)) (hM : VDisj M) : (DM M).card = 3 ^ M.card := by
  classical
  induction M using Finset.induction_on with
  | empty =>
    have : DM (∅ : Finset (GraphEdge n)) = {∅} := by
      ext S
      rw [mem_DM]
      have : verts (∅ : Finset (GraphEdge n)) = ∅ := by simp [verts]
      rw [this, subset_empty]
      simp [eM]
    simp [this]
  | insert e M' he ih =>
    have hed := EdgeData.of_insert hM he
    have := hed.card_decomp (fun _ => True)
    simp only [filter_true] at this
    rw [this, ih (hM.mono (subset_insert _ _)), card_insert_of_notMem he, pow_succ]
    ring

end Pool.P0002
end

-- ===== pool module Pool.P0008.Struct =====
section

namespace Pool.P0008

open NegationsSmallDepth Finset MvPolynomial
open scoped Pointwise

variable {n : ℕ}

/-- Monomials on the variable set `Fin n × Bool`. -/
abbrev Mono (n : ℕ) := (Fin n × Bool) →₀ ℕ

/-- The parts touched by a monomial. -/
def parts (u : Mono n) : Finset (Fin n) :=
  univ.filter fun i => u (i, false) + u (i, true) ≠ 0

/-- Set-multilinear target sets. -/
def SetML (T : Set (Mono n)) : Prop :=
  ∀ m ∈ T, ∀ i : Fin n, m (i, false) + m (i, true) = 1

/-- Mixing two assignments along `Y`. -/
def mixA (Y : Finset (Fin n)) (a a' : Fin n → Bool) : Fin n → Bool :=
  fun i => if i ∈ Y then a i else a' i

/-- A good rectangle: balanced (`n ≤ 3|Y| < 2n`), mix-closed along `Y`, inside `T`. -/
def GoodRect (T : Set (Mono n)) (p : Finset (Fin n) × Set (Fin n → Bool)) : Prop :=
  n ≤ 3 * p.1.card ∧ 3 * p.1.card < 2 * n ∧
    (∀ a ∈ p.2, ∀ a' ∈ p.2, mixA p.1 a a' ∈ p.2) ∧ ∀ a ∈ p.2, expVec a ∈ T

theorem mem_parts {u : Mono n} {i : Fin n} : i ∈ parts u ↔ u (i, false) + u (i, true) ≠ 0 := by
  simp [parts]

theorem parts_compl {T : Set (Mono n)} (hT : SetML T) {u w : Mono n} (h : u + w ∈ T)
    (i : Fin n) : i ∈ parts u ↔ i ∉ parts w := by
  have := hT _ h i
  simp only [Finsupp.add_apply] at this
  rw [mem_parts, mem_parts]
  omega

theorem eq_zero_of_notMem_parts {u : Mono n} {i : Fin n} (h : i ∉ parts u) (b : Bool) :
    u (i, b) = 0 := by
  rw [mem_parts] at h
  cases b <;> omega

/-- Rectangle from a sumset. -/
theorem rect_of_sumset {T : Set (Mono n)} (hT : SetML T) (U W : Set (Mono n))
    (hUW : ∀ u ∈ U, ∀ w ∈ W, u + w ∈ T) {u0 w0 : Mono n} (hu0 : u0 ∈ U) (hw0 : w0 ∈ W) :
    ∀ a ∈ {a : Fin n → Bool | ∃ u ∈ U, ∃ w ∈ W, u + w = expVec a},
    ∀ a' ∈ {a : Fin n → Bool | ∃ u ∈ U, ∃ w ∈ W, u + w = expVec a},
      mixA (parts u0) a a' ∈ {a : Fin n → Bool | ∃ u ∈ U, ∃ w ∈ W, u + w = expVec a} := by
  rintro a ⟨u, hu, w, hw, hav⟩ a' ⟨u', hu', w', hw', hav'⟩
  refine ⟨u, hu, w', hw', ?_⟩
  -- parts u = parts u0, parts w = parts w' = (parts u0)ᶜ, parts u' = parts u0
  have pu : ∀ i, i ∈ parts u ↔ i ∈ parts u0 := fun i => by
    rw [parts_compl hT (hUW u hu w0 hw0), parts_compl hT (hUW u0 hu0 w0 hw0)]
  have pu' : ∀ i, i ∈ parts u' ↔ i ∈ parts u0 := fun i => by
    rw [parts_compl hT (hUW u' hu' w0 hw0), parts_compl hT (hUW u0 hu0 w0 hw0)]
  have pw : ∀ i, i ∈ parts w ↔ i ∉ parts u0 := fun i => by
    rw [← pu, parts_compl hT (hUW u hu w hw)]; tauto
  have pw' : ∀ i, i ∈ parts w' ↔ i ∉ parts u0 := fun i => by
    rw [parts_compl hT (hUW u0 hu0 w' hw')]; tauto
  ext ⟨i, b⟩
  have ha := congrArg (fun m => m (i, b)) hav
  have ha' := congrArg (fun m => m (i, b)) hav'
  simp only [Finsupp.add_apply] at ha ha' ⊢
  rw [expVec_apply] at ha ha' ⊢
  unfold mixA
  by_cases hi : i ∈ parts u0
  · rw [if_pos hi]
    have h1 : w (i, b) = 0 := eq_zero_of_notMem_parts (fun h => (pw i).1 h hi) b
    have h2 : w' (i, b) = 0 := eq_zero_of_notMem_parts (fun h => (pw' i).1 h hi) b
    omega
  · rw [if_neg hi]
    have h1 : u (i, b) = 0 := eq_zero_of_notMem_parts (fun h => hi ((pu i).1 h)) b
    have h2 : u' (i, b) = 0 := eq_zero_of_notMem_parts (fun h => hi ((pu' i).1 h)) b
    omega

/-- No cancellation in products of polynomials with nonnegative coefficients. -/
theorem add_mem_support_mul {p q : MvPolynomial (Fin n × Bool) ℝ}
    (hp : ∀ m, 0 ≤ p.coeff m) (hq : ∀ m, 0 ≤ q.coeff m) {x y : Mono n}
    (hx : x ∈ p.support) (hy : y ∈ q.support) : x + y ∈ (p * q).support := by
  classical
  rw [mem_support_iff] at hx hy ⊢
  rw [coeff_mul]
  apply ne_of_gt
  have hpos : 0 < p.coeff x * q.coeff y :=
    mul_pos (lt_of_le_of_ne (hp x) (Ne.symm hx)) (lt_of_le_of_ne (hq y) (Ne.symm hy))
  refine lt_of_lt_of_le hpos ?_
  refine Finset.single_le_sum (f := fun a : Mono n × Mono n => p.coeff a.1 * q.coeff a.2)
    (fun a _ => mul_nonneg (hp _) (hq _)) (a := (x, y)) ?_
  simp

theorem mem_support_add_left {p q : MvPolynomial (Fin n × Bool) ℝ}
    (hp : ∀ m, 0 ≤ p.coeff m) (hq : ∀ m, 0 ≤ q.coeff m) {x : Mono n}
    (hx : x ∈ p.support) : x ∈ (p + q).support := by
  rw [mem_support_iff] at hx ⊢
  rw [coeff_add]
  have := lt_of_le_of_ne (hp x) (Ne.symm hx)
  have := hq x
  intro h; linarith

theorem parts_add_card_le (x y : Mono n) : (parts (x + y)).card ≤ (parts x).card + (parts y).card := by
  have : parts (x + y) ⊆ parts x ∪ parts y := by
    intro i hi
    rw [mem_union, mem_parts, mem_parts]
    rw [mem_parts] at hi
    simp only [Finsupp.add_apply] at hi
    omega
  exact (card_le_card this).trans (card_union_le _ _)

/-- **Structure lemma.** A monotone formula, in a context `Q`, yields at most `size` good
rectangles covering every set-multilinear completion of its large-part monomials. -/
theorem structure_lemma (hn : 2 ≤ n) {T : Set (Mono n)} (hT : SetML T)
    (F : ACirc (Fin n × Bool)) (hF : F.IsMonotone) :
    ∀ Q : Set (Mono n), (∀ u ∈ F.toPoly.support, ∀ v ∈ Q, u + v ∈ T) →
    ∃ L : List (Finset (Fin n) × Set (Fin n → Bool)), L.length ≤ F.size ∧
      (∀ p ∈ L, GoodRect T p) ∧
      ∀ u ∈ F.toPoly.support, ∀ v ∈ Q, ∀ a, u + v = expVec a → 2 * n ≤ 3 * (parts u).card →
        ∃ p ∈ L, a ∈ p.2 := by
  classical
  induction hF with
  | var s =>
    intro Q _
    refine ⟨[], by simp, by simp, ?_⟩
    intro u hu v _ a _ hpart
    exfalso
    simp only [ACirc.toPoly, support_X, mem_singleton] at hu
    subst hu
    have hz : ∀ i : Fin n, i ≠ s.1 → ∀ b, (Finsupp.single s 1 : Mono n) (i, b) = 0 := by
      intro i hi b
      rw [Finsupp.single_apply, if_neg]
      intro h'; apply hi; rw [h']
    have : (parts (Finsupp.single s 1 : Mono n)).card ≤ 1 := by
      apply card_le_one.2
      intro i hi j hj
      rw [mem_parts] at hi hj
      have hi' : i = s.1 := by
        by_contra h; exact hi (by rw [hz i h, hz i h])
      have hj' : j = s.1 := by
        by_contra h; exact hj (by rw [hz j h, hz j h])
      rw [hi', hj']
    omega
  | const hr =>
    intro Q _
    refine ⟨[], by simp, by simp, ?_⟩
    intro u hu v _ a _ hpart
    exfalso
    simp only [ACirc.toPoly] at hu
    have hu0 : u = 0 := by
      rw [mem_support_iff, coeff_C] at hu
      by_contra h; exact hu (if_neg (Ne.symm h))
    subst hu0
    have : parts (0 : Mono n) = ∅ := by ext i; simp [parts]
    rw [this] at hpart
    simp at hpart
    omega
  | @add l r hl hr ihl ihr =>
    intro Q hQ
    have hpl := ACirc.coeff_nonneg_of_monotone hl
    have hpr := ACirc.coeff_nonneg_of_monotone hr
    have hsl : ∀ u ∈ l.toPoly.support, u ∈ (ACirc.add l r).toPoly.support := fun u hu => by
      simp only [ACirc.toPoly]; exact mem_support_add_left hpl hpr hu
    have hsr : ∀ u ∈ r.toPoly.support, u ∈ (ACirc.add l r).toPoly.support := fun u hu => by
      simp only [ACirc.toPoly]; rw [add_comm]; exact mem_support_add_left hpr hpl hu
    obtain ⟨L1, hL1, gL1, cL1⟩ := ihl Q (fun u hu v hv => hQ u (hsl u hu) v hv)
    obtain ⟨L2, hL2, gL2, cL2⟩ := ihr Q (fun u hu v hv => hQ u (hsr u hu) v hv)
    refine ⟨L1 ++ L2, ?_, ?_, ?_⟩
    · simp only [List.length_append, ACirc.size]; omega
    · intro p hp
      rcases List.mem_append.1 hp with h | h
      exacts [gL1 p h, gL2 p h]
    · intro u hu v hv a hua hpart
      simp only [ACirc.toPoly] at hu
      rcases mem_union.1 (support_add hu) with h | h
      · obtain ⟨p, hp, hap⟩ := cL1 u h v hv a hua hpart
        exact ⟨p, List.mem_append_left _ hp, hap⟩
      · obtain ⟨p, hp, hap⟩ := cL2 u h v hv a hua hpart
        exact ⟨p, List.mem_append_right _ hp, hap⟩
  | @mul l r hl hr ihl ihr =>
    intro Q hQ
    have hpl := ACirc.coeff_nonneg_of_monotone hl
    have hpr := ACirc.coeff_nonneg_of_monotone hr
    have hprod : ∀ x ∈ l.toPoly.support, ∀ y ∈ r.toPoly.support,
        x + y ∈ (ACirc.mul l r).toPoly.support := fun x hx y hy => by
      simp only [ACirc.toPoly]; exact add_mem_support_mul hpl hpr hx hy
    let Ql : Set (Mono n) := {w | ∃ y ∈ r.toPoly.support, ∃ v ∈ Q, w = y + v}
    let Qr : Set (Mono n) := {w | ∃ x ∈ l.toPoly.support, ∃ v ∈ Q, w = x + v}
    have hQl : ∀ x ∈ l.toPoly.support, ∀ w ∈ Ql, x + w ∈ T := by
      rintro x hx w ⟨y, hy, v, hv, rfl⟩
      rw [← add_assoc]; exact hQ _ (hprod x hx y hy) v hv
    have hQr : ∀ y ∈ r.toPoly.support, ∀ w ∈ Qr, y + w ∈ T := by
      rintro y hy w ⟨x, hx, v, hv, rfl⟩
      rw [show y + (x + v) = (x + y) + v by abel]; exact hQ _ (hprod x hx y hy) v hv
    obtain ⟨L1, hL1, gL1, cL1⟩ := ihl Ql hQl
    obtain ⟨L2, hL2, gL2, cL2⟩ := ihr Qr hQr
    obtain ⟨E, hElen, gE, cE⟩ : ∃ E : List (Finset (Fin n) × Set (Fin n → Bool)),
        E.length ≤ 1 ∧ (∀ p ∈ E, GoodRect T p) ∧
        ∀ x ∈ l.toPoly.support, ∀ y ∈ r.toPoly.support, ∀ v ∈ Q, ∀ a, x + y + v = expVec a →
          3 * (parts x).card < 2 * n → 3 * (parts y).card < 2 * n →
          2 * n ≤ 3 * ((parts x).card + (parts y).card) → ∃ p ∈ E, a ∈ p.2 := by
      by_cases hw : ∃ x ∈ l.toPoly.support, ∃ y ∈ r.toPoly.support, ∃ v ∈ Q,
          3 * (parts x).card < 2 * n ∧ 3 * (parts y).card < 2 * n ∧
          2 * n ≤ 3 * ((parts x).card + (parts y).card)
      · obtain ⟨x0, hx0, y0, hy0, v0, hv0, h1, h2, h3⟩ := hw
        by_cases hxy : (parts y0).card ≤ (parts x0).card
        · refine ⟨[(parts x0, {a | ∃ u ∈ (l.toPoly.support : Set (Mono n)), ∃ w ∈ Ql,
            u + w = expVec a})], by simp, ?_, ?_⟩
          · intro p hp
            rw [List.mem_singleton] at hp
            subst hp
            refine ⟨by dsimp only; omega, h1, rect_of_sumset hT _ _ hQl hx0 ⟨y0, hy0, v0, hv0, rfl⟩, ?_⟩
            rintro a ⟨u, hu, w, hw, h⟩; rw [← h]; exact hQl u hu w hw
          · intro x hx y hy v hv a h _ _ _
            exact ⟨_, List.mem_singleton_self _, x, hx, y + v, ⟨y, hy, v, hv, rfl⟩,
              by rw [← h, add_assoc]⟩
        · refine ⟨[(parts y0, {a | ∃ u ∈ (r.toPoly.support : Set (Mono n)), ∃ w ∈ Qr,
            u + w = expVec a})], by simp, ?_, ?_⟩
          · intro p hp
            rw [List.mem_singleton] at hp
            subst hp
            refine ⟨by dsimp only; omega, h2, rect_of_sumset hT _ _ hQr hy0 ⟨x0, hx0, v0, hv0, rfl⟩, ?_⟩
            rintro a ⟨u, hu, w, hw, h⟩; rw [← h]; exact hQr u hu w hw
          · intro x hx y hy v hv a h _ _ _
            exact ⟨_, List.mem_singleton_self _, y, hy, x + v, ⟨x, hx, v, hv, rfl⟩,
              by rw [← h]; abel⟩
      · refine ⟨[], by simp, by simp, ?_⟩
        intro x hx y hy v hv a _ c1 c2 c3
        exact absurd ⟨x, hx, y, hy, v, hv, c1, c2, c3⟩ hw
    refine ⟨L1 ++ L2 ++ E, ?_, ?_, ?_⟩
    · simp only [List.length_append, ACirc.size]; omega
    · intro p hp
      rcases List.mem_append.1 hp with h | h
      · rcases List.mem_append.1 h with h | h
        exacts [gL1 p h, gL2 p h]
      · exact gE p h
    · intro u hu v hv a hua hpart
      simp only [ACirc.toPoly] at hu
      obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.1 (support_mul _ _ hu)
      have hc := parts_add_card_le x y
      by_cases cx : 2 * n ≤ 3 * (parts x).card
      · obtain ⟨p, hp, hap⟩ := cL1 x hx (y + v) ⟨y, hy, v, hv, rfl⟩ a
          (by rw [← hua, add_assoc]) cx
        exact ⟨p, List.mem_append_left _ (List.mem_append_left _ hp), hap⟩
      by_cases cy : 2 * n ≤ 3 * (parts y).card
      · obtain ⟨p, hp, hap⟩ := cL2 y hy (x + v) ⟨x, hx, v, hv, rfl⟩ a
          (by rw [← hua]; abel) cy
        exact ⟨p, List.mem_append_left _ (List.mem_append_right _ hp), hap⟩
      obtain ⟨p, hp, hap⟩ := cE x hx y hy v hv a hua (by omega) (by omega) (by omega)
      exact ⟨p, List.mem_append_right _ hp, hap⟩

end Pool.P0008
end

-- ===== pool module Pool.P0008.Lower =====
section

namespace Pool.P0008

open NegationsSmallDepth Finset MvPolynomial Pool.P0002

variable {n : ℕ}

/-! ### The support of the graph polynomial -/

theorem coeff_graphPoly_expVec (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (a : Fin n → Bool) :
    (graphPoly G).coeff (expVec a) = ((edgeCount G (suppOf a) : ℝ) - 1) ^ 2 := by
  classical
  unfold graphPoly
  rw [coeff_sum, sum_eq_single a]
  · rw [coeff_monomial, if_pos rfl]
  · intro b _ hb
    rw [coeff_monomial, if_neg]
    intro h; exact hb (expVec_injective h)
  · intro h; exact absurd (mem_univ a) h

theorem expVec_mem_support_iff (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (a : Fin n → Bool) :
    expVec a ∈ (graphPoly G).support ↔ edgeCount G (suppOf a) ≠ 1 := by
  rw [mem_support_iff, coeff_graphPoly_expVec]
  constructor
  · intro h h1; apply h; rw [h1]; norm_num
  · intro h h0
    apply h
    have : (edgeCount G (suppOf a) : ℝ) - 1 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h0
    exact_mod_cast (sub_eq_zero.1 this)

theorem parts_expVec (a : Fin n → Bool) : parts (expVec a) = univ := by
  ext i
  simp only [mem_parts, expVec_apply, mem_univ, iff_true]
  cases a i <;> simp

/-- The rectangle cover produced by a monotone formula for `graphPoly G`. -/
theorem rect_cover (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (F : ACirc (Fin n × Bool)) (hF : F.IsMonotone) (hFG : F.toPoly = graphPoly G) :
    ∃ L : List (Finset (Fin n) × Set (Fin n → Bool)), L.length ≤ F.size ∧
      (∀ p ∈ L, GoodRect (↑(graphPoly G).support) p) ∧
      ∀ a, edgeCount G (suppOf a) ≠ 1 → ∃ p ∈ L, a ∈ p.2 := by
  have hT : SetML (↑(graphPoly G).support : Set (Mono n)) :=
    fun m hm i => graphPoly_isSetMultilinear G m hm i
  obtain ⟨L, hL, gL, cL⟩ := structure_lemma hn hT F hF {0} (by
    intro u hu v hv
    rw [Set.mem_singleton_iff] at hv
    subst hv
    rw [add_zero, ← hFG]; exact hu)
  refine ⟨L, hL, gL, fun a ha => ?_⟩
  refine cL (expVec a) ?_ 0 rfl a (add_zero _) ?_
  · rw [hFG]; exact (expVec_mem_support_iff G a).2 ha
  · rw [parts_expVec, card_univ, Fintype.card_fin]; omega

/-! ### From assignments to sets -/

/-- Indicator assignment of a set. -/
def ind (S : Finset (Fin n)) : Fin n → Bool := fun i => decide (i ∈ S)

theorem suppOf_ind (S : Finset (Fin n)) : suppOf (ind S) = S := by
  ext i; simp [suppOf, ind]

theorem mixA_ind (Y S S' : Finset (Fin n)) : mixA Y (ind S) (ind S') = ind (mixS Y S S') := by
  funext i
  simp only [mixA, ind, mixS, mem_union, mem_inter, mem_sdiff]
  by_cases h : i ∈ Y <;> simp [h]

theorem mixClosed_of_goodRect {T : Set (Mono n)} {p : Finset (Fin n) × Set (Fin n → Bool)}
    (hp : GoodRect T p) : MixClosed p.1 fun S => ind S ∈ p.2 := by
  intro S S' h1 h2
  have := hp.2.2.1 _ h1 _ h2
  rwa [mixA_ind] at this

/-! ### Edge counts inside an induced matching -/

theorem edgeCount_eq_eM (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {M : Finset (GraphEdge n)}
    (hM : IsInducedMatching G M) {S : Finset (Fin n)} (hS : S ⊆ verts M) :
    edgeCount G S = eM M S := by
  classical
  unfold edgeCount eM
  symm
  apply card_bij (fun e _ => e.1)
  · intro e he
    simp only [mem_filter] at he
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨e.2, hM.1 e he.1, he.2.1, he.2.2⟩
  · intro e₁ _ e₂ _ h
    exact Subtype.ext h
  · intro b hb
    simp only [mem_filter, mem_univ, true_and] at hb
    obtain ⟨hlt, hadj, hu, hv⟩ := hb
    obtain ⟨e₁, he₁, hu'⟩ := mem_verts.1 (hS hu)
    obtain ⟨e₂, he₂, hv'⟩ := mem_verts.1 (hS hv)
    have heq : e₁ = e₂ := by
      by_contra hne
      have := hM.2.2 e₁ he₁ e₂ he₂ hne
      rcases hu' with h1 | h1 <;> rcases hv' with h2 | h2 <;>
        · rw [h1, h2] at hadj; tauto
    subst heq
    have hlt' := e₁.2
    have hb : b = e₁.1 := by
      rcases hu' with h1 | h1 <;> rcases hv' with h2 | h2
      · exact absurd (h1.trans h2.symm) (ne_of_lt hlt)
      · exact Prod.ext h1 h2
      · rw [h1, h2] at hlt; exact absurd (hlt.trans hlt') (lt_irrefl _)
      · exact absurd (h1.trans h2.symm) (ne_of_lt hlt)
    refine ⟨e₁, ?_, hb.symm⟩
    simp only [mem_filter]
    refine ⟨he₁, ?_, ?_⟩
    · rw [← hb]; exact hu
    · rw [← hb]; exact hv

/-! ### Perturbing a loosely balanced partition -/

theorem cross_insert_le (M : Finset (GraphEdge n)) (hM : VDisj M) (Y : Finset (Fin n)) (z : Fin n) :
    cross M (insert z Y) ≤ cross M Y + 1 := by
  classical
  unfold cross
  have hsub : (M.filter fun e => (e.1.1 ∈ insert z Y ∧ e.1.2 ∉ insert z Y) ∨
      (e.1.1 ∉ insert z Y ∧ e.1.2 ∈ insert z Y)) ⊆
      (M.filter fun e => (e.1.1 ∈ Y ∧ e.1.2 ∉ Y) ∨ (e.1.1 ∉ Y ∧ e.1.2 ∈ Y)) ∪
      M.filter fun e => e.1.1 = z ∨ e.1.2 = z := by
    intro e he
    simp only [mem_filter, mem_union, mem_insert] at he ⊢
    by_cases h1 : e.1.1 = z
    · exact Or.inr ⟨he.1, Or.inl h1⟩
    by_cases h2 : e.1.2 = z
    · exact Or.inr ⟨he.1, Or.inr h2⟩
    left
    refine ⟨he.1, ?_⟩
    simp only [h1, h2, false_or] at he
    exact he.2
  have hone : (M.filter fun e => e.1.1 = z ∨ e.1.2 = z).card ≤ 1 := by
    apply card_le_one.2
    intro e₁ h₁ e₂ h₂
    simp only [mem_filter] at h₁ h₂
    apply hM e₁ h₁.1 e₂ h₂.1
    rcases h₁.2 with h | h <;> rcases h₂.2 with h' | h' <;> rw [h, h'] <;> simp
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (by omega))

theorem perturb (hn : 4 ≤ n) (Y : Finset (Fin n)) (h1 : n ≤ 3 * Y.card) (h2 : 3 * Y.card < 2 * n) :
    ∃ Y' : Finset (Fin n), (n ≤ 3 * Y'.card ∧ 3 * Y'.card < 2 * n) ∧
      (n ≤ 3 * Y'ᶜ.card ∧ 3 * Y'ᶜ.card < 2 * n) ∧
      ∀ M : Finset (GraphEdge n), VDisj M → cross M Y' ≤ cross M Y + 1 := by
  classical
  have hY : Y.card ≤ n := by simpa using card_le_univ Y
  by_cases h : n < 3 * Y.card
  · refine ⟨Y, ⟨h1, h2⟩, ?_, fun M _ => by omega⟩
    rw [card_compl, Fintype.card_fin]; omega
  · have hne : Y ≠ univ := by
      intro hu; rw [hu, card_univ, Fintype.card_fin] at h2; omega
    obtain ⟨z, hz⟩ : ∃ z, z ∉ Y := by
      by_contra hc; push Not at hc; exact hne (eq_univ_of_forall hc)
    have hc : (insert z Y).card = Y.card + 1 := card_insert_of_notMem hz
    refine ⟨insert z Y, ⟨by omega, by omega⟩, ?_, fun M hM => cross_insert_le M hM Y z⟩
    rw [card_compl, Fintype.card_fin, hc]; omega

/-! ### Union bound -/

theorem union_bound {ι β : Type*} [Fintype β] (s : Finset ι) (μ : β → ℝ) (hμ0 : ∀ M, 0 ≤ μ M)
    (hμ1 : ∑ M, μ M = 1) (bad : ι → β → Prop) [∀ i, DecidablePred (bad i)] (ε : ℝ)
    (hb : ∀ i ∈ s, ∑ M, (if bad i M then μ M else 0) ≤ ε) (hs : (s.card : ℝ) * ε < 1) :
    ∃ M, μ M ≠ 0 ∧ ∀ i ∈ s, ¬ bad i M := by
  by_contra hcon
  push Not at hcon
  have hpt : ∀ M, μ M ≤ ∑ i ∈ s, (if bad i M then μ M else 0) := by
    intro M
    by_cases hM : μ M = 0
    · rw [hM]; exact sum_nonneg fun i _ => by split_ifs <;> simp
    · obtain ⟨i, hi, hbad⟩ := hcon M hM
      have := single_le_sum (f := fun i => if bad i M then μ M else 0)
        (fun j _ => by split_ifs <;> simp [hμ0]) hi
      simpa [hbad] using this
  have h1 : (1 : ℝ) ≤ ∑ i ∈ s, ∑ M, (if bad i M then μ M else 0) := by
    rw [← hμ1, sum_comm]; exact sum_le_sum fun M _ => hpt M
  have h2 : ∑ i ∈ s, ∑ M, (if bad i M then μ M else 0) ≤ s.card * ε := by
    have := sum_le_sum hb
    simpa using this
  linarith

/-! ### Counting with an induced matching -/

theorem lb_count (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (M : Finset (GraphEdge n))
    (hM : IsInducedMatching G M) (L : List (Finset (Fin n) × Set (Fin n → Bool)))
    (gL : ∀ p ∈ L, GoodRect (↑(graphPoly G).support) p)
    (cL : ∀ a, edgeCount G (suppOf a) ≠ 1 → ∃ p ∈ L, a ∈ p.2) (k0 : ℕ)
    (hk : ∀ p ∈ L, k0 ≤ cross M p.1) : 3 ^ k0 ≤ L.length * 2 ^ k0 := by
  classical
  have hV : VDisj M := hM.2.1
  let fam : Fin L.length → Finset (Finset (Fin n)) :=
    fun i => (DM M).filter fun S => ind S ∈ (L.get i).2
  have hcov : DM M ⊆ univ.biUnion fam := by
    intro S hS
    have hS' := mem_DM.1 hS
    have he : edgeCount G (suppOf (ind S)) ≠ 1 := by
      rw [suppOf_ind, edgeCount_eq_eM G hM hS'.1, hS'.2]; omega
    obtain ⟨p, hp, hap⟩ := cL _ he
    obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hp
    exact mem_biUnion.2 ⟨i, mem_univ _, mem_filter.2 ⟨hS, hap⟩⟩
  have hbound : ∀ i, (fam i).card * 3 ^ k0 ≤ 2 ^ k0 * 3 ^ M.card := by
    intro i
    have hp := gL _ (List.get_mem L i)
    have kw := kaibel_weltge (L.get i).1 M hV (fun S => ind S ∈ (L.get i).2)
      (mixClosed_of_goodRect hp) (by
        intro S hS hR
        have := (expVec_mem_support_iff G (ind S)).1 (hp.2.2.2 _ hR)
        rwa [suppOf_ind, edgeCount_eq_eM G hM hS] at this)
    obtain ⟨j, hj⟩ : ∃ j, cross M (L.get i).1 = k0 + j :=
      ⟨cross M (L.get i).1 - k0, by have := hk _ (List.get_mem L i); omega⟩
    rw [hj, pow_add, pow_add] at kw
    have h23 : 2 ^ j ≤ 3 ^ j := Nat.pow_le_pow_left (by norm_num) j
    have : (fam i).card * 3 ^ k0 * 3 ^ j ≤ 2 ^ k0 * 3 ^ M.card * 3 ^ j := by
      calc (fam i).card * 3 ^ k0 * 3 ^ j = (fam i).card * (3 ^ k0 * 3 ^ j) := by ring
        _ ≤ 2 ^ k0 * 2 ^ j * 3 ^ M.card := kw
        _ ≤ 2 ^ k0 * 3 ^ j * 3 ^ M.card := by gcongr
        _ = 2 ^ k0 * 3 ^ M.card * 3 ^ j := by ring
    exact Nat.le_of_mul_le_mul_right this (by positivity)
  have hsum : 3 ^ M.card * 3 ^ k0 ≤ L.length * (2 ^ k0 * 3 ^ M.card) := by
    have hc := card_DM M hV
    calc 3 ^ M.card * 3 ^ k0 = (DM M).card * 3 ^ k0 := by rw [hc]
      _ ≤ (univ.biUnion fam).card * 3 ^ k0 :=
          Nat.mul_le_mul_right _ (card_le_card hcov)
      _ ≤ (∑ i, (fam i).card) * 3 ^ k0 := Nat.mul_le_mul_right _ card_biUnion_le
      _ = ∑ i, (fam i).card * 3 ^ k0 := by rw [sum_mul]
      _ ≤ ∑ _i : Fin L.length, 2 ^ k0 * 3 ^ M.card := sum_le_sum fun i _ => hbound i
      _ = L.length * (2 ^ k0 * 3 ^ M.card) := by simp
  have : 3 ^ k0 * 3 ^ M.card ≤ L.length * 2 ^ k0 * 3 ^ M.card := by
    calc 3 ^ k0 * 3 ^ M.card = 3 ^ M.card * 3 ^ k0 := by ring
      _ ≤ _ := hsum
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_right this (by positivity)

end Pool.P0008
end

-- ===== pool module Pool.P0004.Upper =====
section

namespace Pool.P0004

open NegationsSmallDepth Finset MvPolynomial

variable {n : ℕ}

/-- The leaf formula at index `i` for the set `A`: `x_{i,1}` if `i ∈ A`, else `x_{i,0} + x_{i,1}`. -/
def leafF (A : Finset (Fin n)) (i : Fin n) : ACirc (Fin n × Bool) :=
  if i ∈ A then .var (i, true) else .add (.var (i, false)) (.var (i, true))

theorem leafF_size (A : Finset (Fin n)) (i : Fin n) : (leafF A i).size ≤ 3 := by
  unfold leafF; split_ifs <;> simp [ACirc.size]

/-- Coefficient of `x_{i,b}` in the leaf. -/
def leafCoef (A : Finset (Fin n)) (i : Fin n) (b : Bool) : ℝ :=
  if i ∈ A then (if b then 1 else 0) else 1

theorem leafF_toPoly (A : Finset (Fin n)) (i : Fin n) :
    (leafF A i).toPoly = ∑ b : Bool, C (leafCoef A i b) * X (i, b) := by
  unfold leafF leafCoef
  split_ifs <;> simp [ACirc.toPoly, add_comm]

theorem prod_leafCoef (A : Finset (Fin n)) (a : Fin n → Bool) :
    ∏ i, leafCoef A i (a i) = if A ⊆ suppOf a then 1 else 0 := by
  unfold leafCoef
  by_cases h : A ⊆ suppOf a
  · rw [if_pos h]
    apply prod_eq_one
    intro i _
    by_cases hi : i ∈ A
    · have := h hi
      simp only [suppOf, mem_filter, mem_univ, true_and] at this
      simp [hi, this]
    · simp [hi]
  · rw [if_neg h]
    obtain ⟨i, hiA, hia⟩ := not_subset.1 h
    apply prod_eq_zero (mem_univ i)
    simp only [suppOf, mem_filter, mem_univ, true_and] at hia
    simp [hiA, hia]

theorem T_eq (A : Finset (Fin n)) :
    ∏ i, (leafF A i).toPoly =
      ∑ a : Fin n → Bool, monomial (expVec a) (if A ⊆ suppOf a then (1 : ℝ) else 0) := by
  classical
  simp_rw [leafF_toPoly]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro a _
  rw [prod_mul_distrib, ← map_prod, ← monomial_expVec, C_mul_monomial, mul_one,
    prod_leafCoef]

/-- The edges of `G`, as ordered pairs `u < v`. -/
def edges (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Finset (Fin n × Fin n) :=
  univ.filter fun e => e.1 < e.2 ∧ G.Adj e.1 e.2

/-- Vertex set of an optional edge. -/
def vs : Option (Fin n × Fin n) → Finset (Fin n)
  | none => ∅
  | some e => {e.1, e.2}

/-- Sign of an optional edge. -/
def sg : Option (Fin n × Fin n) → ℝ
  | none => -1
  | some _ => 1

theorem edgeCount_eq (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (S : Finset (Fin n)) :
    edgeCount G S = ((edges G).filter fun e => e.1 ∈ S ∧ e.2 ∈ S).card := by
  unfold edgeCount edges
  rw [filter_filter]
  congr 1
  apply filter_congr
  intro e _
  tauto

theorem sum_sg (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (S : Finset (Fin n)) :
    ∑ α ∈ insertNone (edges G), sg α * (if vs α ⊆ S then (1 : ℝ) else 0) =
      (edgeCount G S : ℝ) - 1 := by
  rw [sum_insertNone]
  have h0 : sg (none : Option (Fin n × Fin n)) * (if vs (none : Option (Fin n × Fin n)) ⊆ S then (1 : ℝ) else 0) = -1 := by
    simp [sg, vs]
  have h1 : ∀ e ∈ edges G, sg (some e) * (if vs (some e) ⊆ S then (1 : ℝ) else 0) =
      if e.1 ∈ S ∧ e.2 ∈ S then 1 else 0 := by
    intro e _
    by_cases h : e.1 ∈ S ∧ e.2 ∈ S
    · have : vs (some e) ⊆ S := by simp [vs, insert_subset_iff, h.1, h.2]
      simp [sg, this, h]
    · have : ¬ vs (some e) ⊆ S := by simp only [vs, insert_subset_iff, singleton_subset_iff]; exact h
      simp [sg, this, h]
  rw [h0, sum_congr rfl h1, sum_boole, edgeCount_eq]
  ring

theorem sum_pairs (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (S : Finset (Fin n)) :
    ∑ p ∈ insertNone (edges G) ×ˢ insertNone (edges G),
      sg p.1 * sg p.2 * (if vs p.1 ∪ vs p.2 ⊆ S then (1 : ℝ) else 0) =
      ((edgeCount G S : ℝ) - 1) ^ 2 := by
  rw [← sum_sg G S, sq, sum_mul_sum, sum_product]
  apply sum_congr rfl; intro α _
  apply sum_congr rfl; intro β _
  by_cases h1 : vs α ⊆ S <;> by_cases h2 : vs β ⊆ S <;> simp [union_subset_iff, h1, h2]

theorem graphPoly_eq (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    graphPoly G = ∑ p ∈ insertNone (edges G) ×ˢ insertNone (edges G),
      C (sg p.1 * sg p.2) * ∏ i, (leafF (vs p.1 ∪ vs p.2) i).toPoly := by
  unfold graphPoly
  simp_rw [T_eq, mul_sum, C_mul_monomial]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [← map_sum, ← sum_pairs G (suppOf a)]

theorem upper_bound (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hn : 1 ≤ n) :
    ∃ F : ACirc (Fin n × Bool), F.toPoly = graphPoly G ∧
      (F.size : ℝ) ≤ 35 * ((edgeCount G Finset.univ : ℝ) + 1) ^ 2 * n := by
  classical
  have hT : ∀ A : Finset (Fin n), ∃ F : ACirc (Fin n × Bool),
      F.toPoly = ∏ i, (leafF A i).toPoly ∧ F.size ≤ 4 * n + 1 := by
    intro A
    obtain ⟨F, hF, hs, -⟩ := ACirc.prodOver_exists (univ : Finset (Fin n)) (leafF A)
    refine ⟨F, hF, hs.trans ?_⟩
    have : ∑ i ∈ (univ : Finset (Fin n)), (leafF A i).size ≤ ∑ _i ∈ (univ : Finset (Fin n)), 3 :=
      sum_le_sum fun i _ => leafF_size A i
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at this
    simp only [card_univ, Fintype.card_fin]
    omega
  choose Tf hTf using hT
  let P := insertNone (edges G) ×ˢ insertNone (edges G)
  let term : Option (Fin n × Fin n) × Option (Fin n × Fin n) → ACirc (Fin n × Bool) :=
    fun p => .mul (.const (sg p.1 * sg p.2)) (Tf (vs p.1 ∪ vs p.2))
  obtain ⟨F, hF, hs, -⟩ := ACirc.sumOver_exists P term
  refine ⟨F, ?_, ?_⟩
  · rw [hF, graphPoly_eq]
    apply sum_congr rfl
    intro p _
    simp only [term, ACirc.toPoly, (hTf _).1]
  · have hm : edgeCount G univ = (edges G).card := by
      rw [edgeCount_eq]; congr 1; apply filter_true_of_mem; simp
    have hP : P.card = ((edges G).card + 1) ^ 2 := by
      simp only [P, card_product, card_insertNone]; ring
    have hterm : ∑ p ∈ P, (term p).size ≤ ∑ _p ∈ P, (4 * n + 3) :=
      sum_le_sum fun p _ => by
        simp only [term, ACirc.size]; have := (hTf (vs p.1 ∪ vs p.2)).2; omega
    rw [sum_const, smul_eq_mul, hP] at hterm
    rw [hP] at hs
    rw [hm]
    have key : F.size ≤ 35 * ((edges G).card + 1) ^ 2 * n := by
      have h1 : 1 ≤ ((edges G).card + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
      nlinarith
    exact_mod_cast key

end Pool.P0004
end

-- ===== pool module Pool.P0008.Proof =====
section

namespace Pool.P0008

open NegationsSmallDepth Finset Pool.P0002

variable {n : ℕ}

theorem pow_le_of_nat {k t : ℕ} (h : 3 ^ k ≤ t * 2 ^ k) : (3 / 2 : ℝ) ^ k ≤ t := by
  rw [div_pow, div_le_iff₀ (by positivity)]
  exact_mod_cast h

theorem k0_le (x : ℝ) (hx : 0 ≤ x) : ((⌈x⌉₊ - 1 : ℕ) : ℝ) ≤ x := by
  have h := Nat.ceil_lt_add_one hx
  rcases Nat.eq_zero_or_pos ⌈x⌉₊ with h0 | h0
  · rw [h0]; simpa using hx
  · rw [Nat.cast_sub h0]; push_cast; linarith

theorem k0_ge (x : ℝ) : x - 1 ≤ ((⌈x⌉₊ - 1 : ℕ) : ℝ) := by
  have h := Nat.le_ceil x
  rcases Nat.eq_zero_or_pos ⌈x⌉₊ with h0 | h0
  · rw [h0] at h ⊢; simp at h ⊢; linarith
  · rw [Nat.cast_sub h0]; push_cast; linarith

/-- The lower bound for one graph, from the matching distribution. -/
theorem lower_bound (hn : 4 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (α γ : ℝ)
    (hγ : 0 < γ) (μ : Finset (GraphEdge n) → ℝ) (hμ0 : ∀ M, 0 ≤ μ M)
    (hμ1 : (∑ M : Finset (GraphEdge n), μ M) = 1)
    (hμM : ∀ M, μ M ≠ 0 → IsInducedMatching G M ∧ M.card = ⌈α * n⌉₊)
    (hμY : ∀ Y Z : Finset (Fin n), Disjoint Y Z → Y ∪ Z = Finset.univ →
          n ≤ 3 * Y.card → 3 * Y.card < 2 * n →
          n ≤ 3 * Z.card → 3 * Z.card < 2 * n →
          (∑ M : Finset (GraphEdge n),
            if (crossingCount G M Y : ℝ) ≤ γ * ⌈α * n⌉₊ then μ M else 0) ≤
            Real.exp (-γ * ⌈α * n⌉₊))
    (F : ACirc (Fin n × Bool)) (hF : F.IsMonotone) (hFG : F.toPoly = graphPoly G) :
    (3 / 2 : ℝ) ^ (⌈γ * ⌈α * n⌉₊⌉₊ - 1) ≤ F.size := by
  classical
  obtain ⟨L, hL, gL, cL⟩ := rect_cover (by omega) G F hF hFG
  set K : ℕ := ⌈α * n⌉₊ with hK
  set k0 : ℕ := ⌈γ * K⌉₊ - 1 with hk0
  have hpert : ∀ i : Fin L.length, ∃ Y' : Finset (Fin n),
      (n ≤ 3 * Y'.card ∧ 3 * Y'.card < 2 * n) ∧ (n ≤ 3 * Y'ᶜ.card ∧ 3 * Y'ᶜ.card < 2 * n) ∧
      ∀ M : Finset (GraphEdge n), VDisj M → cross M Y' ≤ cross M (L.get i).1 + 1 :=
    fun i => perturb hn _ (gL _ (List.get_mem L i)).1 (gL _ (List.get_mem L i)).2.1
  choose Y' hY'1 hY'2 hY'3 using hpert
  suffices hs : (3 / 2 : ℝ) ^ k0 ≤ L.length by
    exact hs.trans (by exact_mod_cast hL)
  have hxnn : 0 ≤ γ * K := by positivity
  by_cases hcase : (L.length : ℝ) * Real.exp (-γ * K) < 1
  · obtain ⟨M, hμM0, hgood⟩ := union_bound (univ : Finset (Fin L.length)) μ hμ0 hμ1
      (fun i M => (crossingCount G M (Y' i) : ℝ) ≤ γ * K) (Real.exp (-γ * K))
      (fun i _ => hμY (Y' i) (Y' i)ᶜ disjoint_compl_right (by ext x; simp)
        (hY'1 i).1 (hY'1 i).2 (hY'2 i).1 (hY'2 i).2)
      (by simpa using hcase)
    obtain ⟨hind, -⟩ := hμM M hμM0
    apply pow_le_of_nat
    apply lb_count G M hind L gL cL k0
    intro p hp
    obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hp
    have h1 := hgood i (mem_univ _)
    simp only [not_le, crossingCount_eq_cross] at h1
    have h2 : ⌈γ * K⌉₊ ≤ cross M (Y' i) := Nat.ceil_le.2 h1.le
    have h3 := hY'3 i M hind.2.1
    omega
  · push Not at hcase
    have hexp : Real.exp (γ * K) ≤ L.length := by
      have := mul_le_mul_of_nonneg_right hcase (Real.exp_pos (γ * K)).le
      rwa [one_mul, mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero,
        mul_one] at this
    refine le_trans ?_ hexp
    calc (3 / 2 : ℝ) ^ k0 ≤ Real.exp 1 ^ k0 := by
          gcongr
          have := Real.add_one_le_exp 1
          linarith
      _ = Real.exp (k0 * 1) := by rw [Real.exp_nat_mul]
      _ ≤ Real.exp (γ * K) := by
          apply Real.exp_le_exp.2
          rw [mul_one, hk0]
          exact k0_le _ hxnn

theorem numeric (α γ : ℝ) (hα : 0 < α) (hγ : 0 < γ) (n : ℕ) (hn : 8 / (α * γ) ≤ n) :
    (2 : ℝ) ^ (α * γ / 4 * n) ≤ (3 / 2 : ℝ) ^ (⌈γ * ⌈α * n⌉₊⌉₊ - 1) := by
  set k0 : ℕ := ⌈γ * ⌈α * n⌉₊⌉₊ - 1 with hk0
  have hy : 8 ≤ α * γ * n := by
    rw [div_le_iff₀ (by positivity)] at hn; linarith
  have hK : α * n ≤ ⌈α * n⌉₊ := Nat.le_ceil _
  have hk : α * γ * n - 1 ≤ (k0 : ℝ) := by
    have := k0_ge (γ * ⌈α * n⌉₊)
    have h2 : γ * (α * n) ≤ γ * ⌈α * n⌉₊ := mul_le_mul_of_nonneg_left hK hγ.le
    rw [hk0]; nlinarith
  have step1 : (2 : ℝ) ^ (α * γ / 4 * n) ≤ (2 : ℝ) ^ ((k0 : ℝ) / 2) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    nlinarith
  refine step1.trans ?_
  apply le_of_pow_le_pow_left₀ (n := 2) two_ne_zero (by positivity)
  rw [← Real.rpow_natCast ((2 : ℝ) ^ ((k0 : ℝ) / 2)), ← Real.rpow_mul (by norm_num)]
  have : (k0 : ℝ) / 2 * ((2 : ℕ) : ℝ) = (k0 : ℝ) := by push_cast; ring
  rw [this, Real.rpow_natCast, ← pow_mul, mul_comm k0 2, pow_mul]
  apply pow_le_pow_left₀ (by norm_num)
  norm_num

theorem main_proof : Pool.Task.Main := by
  intro hmatch d hd
  obtain ⟨α, γ, hα0, -, hγ0, -, H⟩ := hmatch d hd
  refine ⟨α * γ / 4, by positivity, max 4 ⌈8 / (α * γ)⌉₊, ?_⟩
  intro n hN G inst hexp
  have hn4 : 4 ≤ n := le_of_max_le_left hN
  refine ⟨Pool.P0004.upper_bound G (by omega), ?_⟩
  intro F hF hFG
  obtain ⟨μ, hμ0, hμ1, hμM, hμY⟩ := H n G hexp
  have hlb := lower_bound hn4 G α γ hγ0 μ hμ0 hμ1 hμM hμY F hF hFG
  refine le_trans ?_ hlb
  apply numeric α γ hα0 hγ0 n
  have h1 : 8 / (α * γ) ≤ (⌈8 / (α * γ)⌉₊ : ℝ) := Nat.le_ceil _
  have h2 : ⌈8 / (α * γ)⌉₊ ≤ n := le_of_max_le_right hN
  exact h1.trans (by exact_mod_cast h2)

end Pool.P0008
end

-- ===== pool module Pool.P0008.Statement =====
section

namespace Pool.P0008

/-- The official slot `negations_small_depth_separation`: for every degree `d ≥ 2` there are
`c > 0` and `N₀` such that for all `n ≥ N₀` and every `n`-vertex `d`-regular spectral expander `G`,
`graphPoly G` has a formula of size `≤ 35 (e(G)+1)² n`, and every monotone formula computing it
has size `≥ 2^(c n)` (given the matching hypothesis `expanderMatchingProp`). -/
theorem main : Pool.Task.Main := main_proof

end Pool.P0008
end

namespace NegationsSmallDepth
open Finset
-- outside the CHECKPOINT slots.

-- @[checkpoint c7 difficulty=hard]
/-- The arithmetic separation (main theorem), per-degree form with
explicit constants: for every degree `d ≥ 2` there are a `c > 0` and
threshold `N₀` such that for all `n ≥ N₀` and every `n`-vertex
`d`-regular spectral expander `G`, the graph polynomial `P_G`
(a) is computed by an explicit arithmetic formula of size at most
`35·(e(G)+1)²·n` — `O(n³)` for constant-degree expanders — and (b)
every monotone arithmetic formula computing `P_G` has size at least
`2^{c·n}`. The random-matching lemma is taken as the hypothesis
`expanderMatchingProp`. -/
theorem negations_small_depth_separation (hmatch : expanderMatchingProp) :
    ∀ d : ℕ, 2 ≤ d → ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ (n : ℕ) (hN : N₀ ≤ n) (G : SimpleGraph (Fin n))
      [DecidableRel G.Adj], IsExpander G d →
      (∃ F : ACirc (Fin n × Bool), F.toPoly = graphPoly G ∧
          (F.size : ℝ) ≤ 35 * ((edgeCount G Finset.univ : ℝ) + 1) ^ 2 * n) ∧
      ∀ M : ACirc (Fin n × Bool), M.IsMonotone → M.toPoly = graphPoly G →
        (2 : ℝ) ^ (c * n) ≤ M.size := by
  -- CHECKPOINT negations_small_depth_separation BEGIN
  first | exact Pool.P0008.main | (apply Pool.P0008.main <;> assumption)
  -- CHECKPOINT negations_small_depth_separation END

end NegationsSmallDepth
