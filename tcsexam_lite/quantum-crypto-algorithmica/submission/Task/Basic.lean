/-
Self-contained statement layer for a theorem about pseudorandomness: the
discrete Forrelation distribution F_n fools every restriction-closed family
of Boolean functions with bounded level-2 Fourier mass.

With N = 2^n, ε = 1/(100n), and the discrete Forrelation distribution F_n
(f uniform; each g(x) independently ±1 with bias trnc(√(ε2ⁿ)·f̂(x))), every
Boolean C on 2N variables all of whose ±1-restrictions have level-2 Fourier
mass L_{1,2} ≤ t satisfies

  |E_{(f,g)∼F_n}[C(tt f, tt g)] − E_{z uniform}[C(z)]| ≤ O(max(t,1)·log N/√N).

The fixed part (everything above the end-of-fixed-part marker line) keeps
only what the main statement needs: the ±1 sign embedding, the Walsh
characters, the truncation, the parameter ε, the Fourier coefficient, the
Forrelation bias and the F_n expectation functional, multilinear maps with
their level-2 Fourier mass and ±1-restrictions, and two packaged external
facts (a Gaussian-fooling theorem for bounded level-2 Fourier mass, and
explicit Gaussian tail bounds). Fidelity notes live in `tests/reference/`.
-/

import Mathlib

open scoped Matrix
open MeasureTheory ProbabilityTheory
open scoped NNReal

set_option linter.unusedSectionVars false

namespace ForrWalk

/-- Bit strings of length `n`, the index set of the truth tables (there are
`N = 2^n` of them). -/
abbrev Bits (n : ℕ) := Fin n → Bool

/-- The ±1 value of a bit: `false ↦ 1`, `true ↦ −1` (the ±1 basis, with
subsets of [n] read off the −1 coordinates). -/
def sgnVal (b : Bool) : ℝ := if b then -1 else 1

/-- The Walsh character `χ_u(y) = ∏_{i : u i} (±1 value of y i)` as a real
number; under the ±1 reading of `y` this is `∏_{i ∈ S(u)} y_i`. -/
def chi {n : ℕ} (u y : Bits n) : ℝ := ∏ i, if u i then sgnVal (y i) else 1

/-- `trnc(z)`: truncation to `[−1, 1]`. -/
def trnc (z : ℝ) : ℝ := max (-1) (min 1 z)

/-- The bias/variance parameter `ε = 1/(100n)`. -/
noncomputable def epsF (n : ℕ) : ℝ := 1 / (100 * n)

/-- The Fourier coefficient `f̂(u) = 2^{-n} ∑_y χ_u(y)·f(y)` (expectation
normalization). -/
noncomputable def fhat {n : ℕ} (f : Bits n → ℝ) (u : Bits n) : ℝ :=
  (∑ y : Bits n, chi u y * f y) / 2 ^ n

/-- The Forrelation bias of coordinate `x`: `trnc(√(ε·2ⁿ)·f̂(x))`. -/
noncomputable def biasF {n : ℕ} (f : Bits n → ℝ) (x : Bits n) : ℝ :=
  trnc (Real.sqrt (epsF n * 2 ^ n) * fhat f x)

/-- The product weight of `g` under `F_n` given `f`: coordinate `x` takes the
±1 value `g(x)` with probability `(1 + g(x)·bias_x)/2`. -/
noncomputable def forrWt {n : ℕ} (f g : Bits n → Bool) : ℝ :=
  ∏ x, (1 + sgnVal (g x) * biasF (fun x => sgnVal (f x)) x) / 2

/-- `E_{(f,g)∼F_n}[C(tt f, tt g)]` as a finite average: `f` uniform, then `g`
sampled with independent biased coordinates. -/
noncomputable def forrExp {n : ℕ} (C : (Bits n ⊕ Bits n → ℝ) → ℝ) : ℝ :=
  (∑ f : Bits n → Bool, ∑ g : Bits n → Bool,
    forrWt f g * C (Sum.elim (fun x => sgnVal (f x)) (fun x => sgnVal (g x)))) / 2 ^ (2 ^ n)

/-- `E_{z ∼ {±1}^{2N}}[C(z)]`: the uniform average over the cube. -/
noncomputable def unifExp {n : ℕ} (C : (Bits n ⊕ Bits n → ℝ) → ℝ) : ℝ :=
  (∑ z : (Bits n ⊕ Bits n) → Bool, C (fun i => sgnVal (z i))) / 2 ^ (2 * 2 ^ n)

/-- The multilinear map with coefficient function `c`:
`C(z) = ∑_S c(S)·∏_{i∈S} z_i`. -/
def mlEval {κ : Type*} [Fintype κ] (c : Finset κ → ℝ) (z : κ → ℝ) : ℝ :=
  ∑ S : Finset κ, c S * ∏ i ∈ S, z i

/-- The ±1 restriction action: fixed coordinates take their constant, free
coordinates keep `z`. -/
def restr {κ : Type*} (ρ : κ → Option Bool) (z : κ → ℝ) : κ → ℝ :=
  fun i => match ρ i with | some b => sgnVal b | none => z i

/-- The level-2 Fourier mass of a Boolean function, computed from cube
evaluations of its multilinear extension:
`L_{1,2}(g) = ∑_{|S| = 2} |2^{-|κ|} ∑_{z} χ_S(z)·g(z)|`. -/
noncomputable def fourierMass2 {κ : Type*} [Fintype κ] [DecidableEq κ] (g : (κ → ℝ) → ℝ) : ℝ :=
  ∑ S ∈ Finset.univ.powersetCard 2,
    |(∑ z : κ → Bool, (∏ i ∈ S, sgnVal (z i)) * g (fun i => sgnVal (z i))) /
      2 ^ Fintype.card κ|

/-- A Gaussian-fooling theorem for bounded level-2 Fourier mass, packaged as
a hypothesis: a zero-mean multivariate Gaussian with coordinate variances at
most `1/(8 ln(|κ|/δ))` and pairwise covariances at most `δ` fools every
restriction-closed family of level-2 Fourier mass at most `t`, up to `O(δ·t)`.
Stated over an arbitrary finite index type (`ℝ^κ`), with an existential
constant for the `O(·)`, and with the family collapsed to a single function
plus its restrictions. -/
def gaussianFoolingProp : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ (κ : Type) [Fintype κ] [Nonempty κ] [DecidableEq κ]
    (t : ℝ) (_ : 1 ≤ t) (δ : ℝ) (_ : 0 < δ) (_ : δ < 1)
    (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
    (Z : Ω → κ → ℝ) (_ : Measurable Z) (_ : IsGaussian (μ.map Z))
    (_ : ∀ i, ∫ ω, Z ω i ∂μ = 0)
    (_ : ∀ i, variance (fun ω => Z ω i) μ ≤ 1 / (8 * Real.log (Fintype.card κ / δ)))
    (_ : ∀ i j, i ≠ j → |covariance (fun ω => Z ω i) (fun ω => Z ω j) μ| ≤ δ)
    (c : Finset κ → ℝ)
    (_ : ∀ w : κ → Bool, mlEval c (fun i => sgnVal (w i)) = 1 ∨
      mlEval c (fun i => sgnVal (w i)) = -1)
    (_ : ∀ ρ : κ → Option Bool, fourierMass2 (fun z => mlEval c (restr ρ z)) ≤ t),
    |∫ ω, mlEval c (fun i => trnc (Z ω i)) ∂μ - mlEval c 0| ≤ K * δ * t

/-- Explicit Gaussian tail bounds (textbook; packaged as a hypothesis): for
`X ∼ N(0, v)`, the two-sided tail `P(|X| ≥ t) ≤ 2e^{−t²/(2v)}`, and the
truncated second moment bound
`E[X²·1_{|X| ≥ t}] ≤ 2v·(t/√v + √v/t)/√(2π)·e^{−t²/(2v)}` (from the standard
Mill's-ratio bound `1 − Φ(a) ≤ φ(a)/a`). -/
def gaussianTailProp : Prop :=
  (∀ (v : ℝ≥0) (_ : 0 < v) (t : ℝ) (_ : 0 ≤ t),
      (gaussianReal 0 v) {x | t ≤ |x|} ≤ ENNReal.ofReal (2 * Real.exp (-(t ^ 2) / (2 * v)))) ∧
    ∀ (v : ℝ≥0) (_ : 0 < v) (t : ℝ) (_ : 0 < t),
      ∫ x in {x | t ≤ |x|}, x ^ 2 ∂(gaussianReal 0 v) ≤
        2 * (v : ℝ) * (t / Real.sqrt (v : ℝ) + Real.sqrt (v : ℝ) / t) /
          Real.sqrt (2 * Real.pi) * Real.exp (-(t ^ 2) / (2 * (v : ℝ)))

-- END OF FIXED PART — auxiliary definitions and lemmas may be added below,

section

/-- The statement of the official slot `forrelation_pseudorandom`, verbatim (with the section variables it uses and its hypotheses as `∀` binders). A claim PR proves this proposition. -/
def _root_.Pool.Task.Main : Prop :=
  ∀ (hGF : gaussianFoolingProp) (hGT : gaussianTailProp),
    ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ) (hn : 1 ≤ n) (c : Finset (Bits n ⊕ Bits n) → ℝ)
      (hBool : ∀ z : (Bits n ⊕ Bits n) → Bool,
        mlEval c (fun i => sgnVal (z i)) = 1 ∨ mlEval c (fun i => sgnVal (z i)) = -1)
      (t : ℝ) (ht : 0 ≤ t)
      (hL12 : ∀ ρ : Bits n ⊕ Bits n → Option Bool,
        fourierMass2 (fun z => mlEval c (restr ρ z)) ≤ t),
      |forrExp (mlEval c) - unifExp (mlEval c)| ≤
        K * max t 1 * (Real.log ((2 : ℝ) ^ n) / Real.sqrt ((2 : ℝ) ^ n))

end

end ForrWalk

-- ===== pool module Pool.P0002.Basic =====
section

/-! Algebra of multilinear maps for the Forrelation walk: product-weight (rounding) identity,
restriction trick, restricted coefficients, bounds and Lipschitz estimate, formulas for
`forrExp`/`unifExp`, character orthogonality, and Gaussian fooling at a point of the cube. -/

open ForrWalk
open MeasureTheory ProbabilityTheory

namespace Pool.P0002


theorem mlEval_weights {κ O : Type*} [Fintype κ] [Fintype O] [DecidableEq κ]
    (c : Finset κ → ℝ) (w v : κ → O → ℝ) (hw : ∀ i, ∑ o, w i o = 1) :
    mlEval c (fun i => ∑ o, w i o * v i o) =
      ∑ ρ : κ → O, (∏ i, w i (ρ i)) * mlEval c (fun i => v i (ρ i)) := by
  unfold mlEval
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  have key : ∀ ρ : κ → O, (∏ i, w i (ρ i)) * (c S * ∏ i ∈ S, v i (ρ i)) =
      c S * ∏ i, (w i (ρ i) * if i ∈ S then v i (ρ i) else 1) := by
    intro ρ
    rw [Finset.prod_mul_distrib, Fintype.prod_ite_mem]
    ring
  simp_rw [key, ← Finset.mul_sum]
  congr 1
  rw [← Fintype.prod_sum (fun i o => w i o * if i ∈ S then v i o else 1)]
  rw [← Fintype.prod_ite_mem]
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs with h
  · rfl
  · simp [hw i]



/-- weights of the restriction trick -/
noncomputable def rwt (a : ℝ) : Option Bool → ℝ
  | none => 1 - |a|
  | some false => max a 0
  | some true => max (-a) 0

def rval (u : ℝ) : Option Bool → ℝ
  | none => u
  | some b => sgnVal b

theorem sum_rwt (a : ℝ) : ∑ o, rwt a o = 1 := by
  simp [Fintype.sum_option, rwt]
  rcases le_total 0 a with h | h
  · simp [abs_of_nonneg h, max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
  · simp [abs_of_nonpos h, max_eq_right h, max_eq_left (neg_nonneg.mpr h)]

theorem sum_rwt_rval (a u : ℝ) : ∑ o, rwt a o * rval u o = a + (1 - |a|) * u := by
  simp [Fintype.sum_option, rwt, rval, sgnVal]
  rcases le_total 0 a with h | h
  · simp [abs_of_nonneg h, max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring
  · simp [abs_of_nonpos h, max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring

theorem rwt_nonneg {a : ℝ} (ha : |a| ≤ 1) (o : Option Bool) : 0 ≤ rwt a o := by
  rcases o with _ | _ | _ <;> simp [rwt] <;> linarith

theorem restr_eq_rval {κ : Type*} (ρ : κ → Option Bool) (u : κ → ℝ) :
    restr ρ u = fun i => rval (u i) (ρ i) := by
  funext i; unfold restr rval; rcases ρ i with _ | _ <;> rfl

/-- The restriction trick. -/
theorem mlEval_restr_trick {κ : Type*} [Fintype κ] [DecidableEq κ] (c : Finset κ → ℝ)
    (a u : κ → ℝ) :
    mlEval c (fun i => a i + (1 - |a i|) * u i) =
      ∑ ρ : κ → Option Bool, (∏ i, rwt (a i) (ρ i)) * mlEval c (restr ρ u) := by
  have := mlEval_weights c (fun i => rwt (a i)) (fun i => rval (u i)) (fun i => sum_rwt (a i))
  simp only [sum_rwt_rval] at this
  rw [this]
  simp_rw [restr_eq_rval]

theorem sum_prod_weights {κ O : Type*} [Fintype κ] [Fintype O] [DecidableEq κ]
    (w : κ → O → ℝ) (hw : ∀ i, ∑ o, w i o = 1) : ∑ ρ : κ → O, ∏ i, w i (ρ i) = 1 := by
  rw [← Fintype.prod_sum]; simp [hw]



def fixv {κ : Type*} (ρ : κ → Option Bool) (i : κ) : ℝ :=
  match ρ i with | some b => sgnVal b | none => 1

theorem prod_restr {κ : Type*} [DecidableEq κ] (ρ : κ → Option Bool) (z : κ → ℝ) (S : Finset κ) :
    ∏ i ∈ S, restr ρ z i = (∏ i ∈ S, fixv ρ i) * ∏ i ∈ S.filter (fun i => ρ i = none), z i := by
  rw [Finset.prod_filter, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  unfold restr fixv; rcases ρ i with _ | _ <;> simp

/-- Coefficients of the restricted multilinear polynomial. -/
noncomputable def restrCoef {κ : Type*} [Fintype κ] [DecidableEq κ] (c : Finset κ → ℝ)
    (ρ : κ → Option Bool) (T : Finset κ) : ℝ :=
  ∑ S ∈ Finset.univ.filter (fun S : Finset κ => S.filter (fun i => ρ i = none) = T),
    c S * ∏ i ∈ S, fixv ρ i

theorem mlEval_restrCoef {κ : Type*} [Fintype κ] [DecidableEq κ] (c : Finset κ → ℝ)
    (ρ : κ → Option Bool) (z : κ → ℝ) :
    mlEval (restrCoef c ρ) z = mlEval c (restr ρ z) := by
  unfold mlEval restrCoef
  simp_rw [prod_restr, Finset.sum_mul]
  rw [← Finset.sum_fiberwise Finset.univ (fun S : Finset κ => S.filter (fun i => ρ i = none))
    (fun S => c S * ((∏ i ∈ S, fixv ρ i) * ∏ i ∈ S.filter (fun i => ρ i = none), z i))]
  refine Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun S hS => ?_
  rw [(Finset.mem_filter.mp hS).2]; ring

def orR {κ : Type*} (ρ ρ' : κ → Option Bool) : κ → Option Bool := fun i => (ρ i).or (ρ' i)

theorem restr_restr {κ : Type*} (ρ ρ' : κ → Option Bool) (z : κ → ℝ) :
    restr ρ (restr ρ' z) = restr (orR ρ ρ') z := by
  funext i; unfold restr orR; rcases ρ i with _ | _ <;> rfl

theorem restr_sgn {κ : Type*} (ρ : κ → Option Bool) (w : κ → Bool) :
    restr ρ (fun i => sgnVal (w i)) = fun i => sgnVal ((ρ i).getD (w i)) := by
  funext i; unfold restr; rcases ρ i with _ | _ <;> rfl

/-- All hypotheses of the fooling proposition transfer to restrictions. -/
theorem restr_hyps {κ : Type*} [Fintype κ] [DecidableEq κ] (c : Finset κ → ℝ)
    (hBool : ∀ w : κ → Bool, mlEval c (fun i => sgnVal (w i)) = 1 ∨
      mlEval c (fun i => sgnVal (w i)) = -1) (t : ℝ)
    (hL12 : ∀ ρ : κ → Option Bool, fourierMass2 (fun z => mlEval c (restr ρ z)) ≤ t)
    (ρ : κ → Option Bool) :
    (∀ w : κ → Bool, mlEval (restrCoef c ρ) (fun i => sgnVal (w i)) = 1 ∨
      mlEval (restrCoef c ρ) (fun i => sgnVal (w i)) = -1) ∧
    (∀ ρ' : κ → Option Bool,
      fourierMass2 (fun z => mlEval (restrCoef c ρ) (restr ρ' z)) ≤ t) := by
  refine ⟨fun w => ?_, fun ρ' => ?_⟩
  · rw [mlEval_restrCoef, restr_sgn]; exact hBool _
  · simp_rw [mlEval_restrCoef, restr_restr]; exact hL12 _



noncomputable def bwt (a : ℝ) (b : Bool) : ℝ := (1 + sgnVal b * a) / 2

theorem sum_bwt (a : ℝ) : ∑ b, bwt a b = 1 := by
  simp [bwt, sgnVal]; ring

theorem sum_bwt_sgn (a : ℝ) : ∑ b, bwt a b * sgnVal b = a := by
  simp [bwt, sgnVal]; ring

theorem bwt_nonneg {a : ℝ} (ha : |a| ≤ 1) (b : Bool) : 0 ≤ bwt a b := by
  have := abs_le.mp ha
  cases b <;> simp [bwt, sgnVal] <;> linarith

/-- Multilinear extension at a point = average of cube values under independent rounding. -/
theorem mlEval_round {κ : Type*} [Fintype κ] [DecidableEq κ] (c : Finset κ → ℝ) (a : κ → ℝ) :
    mlEval c a = ∑ w : κ → Bool, (∏ i, bwt (a i) (w i)) * mlEval c (fun i => sgnVal (w i)) := by
  have := mlEval_weights c (fun i => bwt (a i)) (fun _ => sgnVal) (fun i => sum_bwt (a i))
  simpa only [sum_bwt_sgn] using this

theorem abs_mlEval_le_one {κ : Type*} [Fintype κ] [DecidableEq κ] (c : Finset κ → ℝ)
    (hBool : ∀ w : κ → Bool, mlEval c (fun i => sgnVal (w i)) = 1 ∨
      mlEval c (fun i => sgnVal (w i)) = -1) (a : κ → ℝ) (ha : ∀ i, |a i| ≤ 1) :
    |mlEval c a| ≤ 1 := by
  rw [mlEval_round]
  calc |∑ w : κ → Bool, (∏ i, bwt (a i) (w i)) * mlEval c (fun i => sgnVal (w i))|
      ≤ ∑ w : κ → Bool, |(∏ i, bwt (a i) (w i)) * mlEval c (fun i => sgnVal (w i))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ w : κ → Bool, ∏ i, bwt (a i) (w i) := by
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [abs_mul, abs_of_nonneg (Finset.prod_nonneg fun i _ => bwt_nonneg (ha i) _)]
        rcases hBool w with h | h <;> simp [h]
    _ = 1 := sum_prod_weights _ (fun i => sum_bwt (a i))

theorem mlEval_update_affine {κ : Type*} [Fintype κ] [DecidableEq κ] (c : Finset κ → ℝ)
    (b : κ → ℝ) (j : κ) (s : ℝ) :
    mlEval c (Function.update b j s) = mlEval c (Function.update b j 0) +
      s * (mlEval c (Function.update b j 1) - mlEval c (Function.update b j 0)) := by
  unfold mlEval
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hj : j ∈ S
  · rw [← Finset.mul_prod_erase S _ hj, ← Finset.mul_prod_erase S _ hj,
      ← Finset.mul_prod_erase S _ hj]
    have e : ∀ x : ℝ, ∏ i ∈ S.erase j, Function.update b j x i = ∏ i ∈ S.erase j, b i := by
      intro x
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    simp only [Function.update_self, e]; ring
  · have e : ∀ x : ℝ, ∏ i ∈ S, Function.update b j x i = ∏ i ∈ S, b i := by
      intro x
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [Function.update_of_ne (by rintro rfl; exact hj hi)]
    simp only [e]; ring

theorem mlEval_update_lip {κ : Type*} [Fintype κ] [DecidableEq κ] (c : Finset κ → ℝ)
    (hBool : ∀ w : κ → Bool, mlEval c (fun i => sgnVal (w i)) = 1 ∨
      mlEval c (fun i => sgnVal (w i)) = -1) (b : κ → ℝ) (hb : ∀ i, |b i| ≤ 1) (j : κ)
    (s s' : ℝ) :
    |mlEval c (Function.update b j s) - mlEval c (Function.update b j s')| ≤ |s - s'| := by
  have hupd : ∀ x : ℝ, |x| ≤ 1 → ∀ i, |Function.update b j x i| ≤ 1 := by
    intro x hx i
    by_cases h : i = j
    · subst h; simpa using hx
    · rw [Function.update_of_ne h]; exact hb i
  have h1 := abs_mlEval_le_one c hBool _ (hupd 1 (by norm_num))
  have h2 := abs_mlEval_le_one c hBool _ (hupd (-1) (by norm_num))
  have a1 := mlEval_update_affine c b j 1
  have a2 := mlEval_update_affine c b j (-1)
  have as := mlEval_update_affine c b j s
  have as' := mlEval_update_affine c b j s'
  set D := mlEval c (Function.update b j 1) - mlEval c (Function.update b j 0)
  have hD : |D| ≤ 1 := by
    have : D = (mlEval c (Function.update b j 1) - mlEval c (Function.update b j (-1))) / 2 := by
      rw [a2]; ring
    rw [this, abs_div, abs_two]
    have := abs_sub _ _ |>.trans (add_le_add h1 h2)
    linarith [abs_sub (mlEval c (Function.update b j 1)) (mlEval c (Function.update b j (-1)))]
  rw [as, as']
  calc |_| = |s - s'| * |D| := by rw [← abs_mul]; ring_nf
    _ ≤ |s - s'| * 1 := mul_le_mul_of_nonneg_left hD (abs_nonneg _)
    _ = |s - s'| := mul_one _



theorem mlEval_lip {κ : Type*} [Fintype κ] [DecidableEq κ] (c : Finset κ → ℝ)
    (hBool : ∀ w : κ → Bool, mlEval c (fun i => sgnVal (w i)) = 1 ∨
      mlEval c (fun i => sgnVal (w i)) = -1) (a a' : κ → ℝ) (ha : ∀ i, |a i| ≤ 1)
    (ha' : ∀ i, |a' i| ≤ 1) :
    |mlEval c a - mlEval c a'| ≤ ∑ i, |a i - a' i| := by
  have key : ∀ T : Finset κ, |mlEval c a - mlEval c (fun i => if i ∈ T then a' i else a i)| ≤
      ∑ i ∈ T, |a i - a' i| := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | insert j T hj ih =>
      set b := fun i => if i ∈ T then a' i else a i with hbdef
      have hb : ∀ i, |b i| ≤ 1 := fun i => by
        simp only [hbdef]; split_ifs; exacts [ha' i, ha i]
      have e1 : (fun i => if i ∈ insert j T then a' i else a i) = Function.update b j (a' j) := by
        funext i
        by_cases h : i = j
        · subst h; simp
        · rw [Function.update_of_ne h]; simp [hbdef, Finset.mem_insert, h]
      have e2 : b = Function.update b j (a j) := by
        funext i
        by_cases h : i = j
        · subst h; simp [hbdef, hj]
        · rw [Function.update_of_ne h]
      rw [e1, Finset.sum_insert hj]
      have := mlEval_update_lip c hBool b hb j (a j) (a' j)
      rw [← e2] at this
      calc _ ≤ |mlEval c a - mlEval c b| + |mlEval c b - mlEval c (Function.update b j (a' j))| :=
            abs_sub_le _ _ _
        _ ≤ _ := by linarith
  have := key Finset.univ
  simpa using this



theorem sum_cube_mlEval {κ : Type*} [Fintype κ] [DecidableEq κ] (c : Finset κ → ℝ) :
    ∑ w : κ → Bool, mlEval c (fun i => sgnVal (w i)) = 2 ^ Fintype.card κ * mlEval c 0 := by
  rw [mlEval_round c 0]
  have : ∀ w : κ → Bool, ∏ i, bwt ((0 : κ → ℝ) i) (w i) = (1 / 2) ^ Fintype.card κ := by
    intro w; simp [bwt, Finset.prod_const]
  simp_rw [this, ← Finset.mul_sum, ← mul_assoc, ← mul_pow]; norm_num

theorem bwt_sgn (b0 b : Bool) : bwt (sgnVal b0) b = if b = b0 then 1 else 0 := by
  cases b0 <;> cases b <;> simp [bwt, sgnVal] <;> norm_num

theorem mlEval_sumElim_round {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (c : Finset (α ⊕ β) → ℝ) (u : α → Bool) (B : β → ℝ) :
    mlEval c (Sum.elim (fun i => sgnVal (u i)) B) =
      ∑ g : β → Bool, (∏ x, bwt (B x) (g x)) *
        mlEval c (Sum.elim (fun i => sgnVal (u i)) (fun x => sgnVal (g x))) := by
  rw [mlEval_round]
  rw [← (Equiv.sumArrowEquivProdArrow α β Bool).symm.sum_comp, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single u]
  · refine Finset.sum_congr rfl fun g _ => ?_
    rw [Fintype.prod_sum_type]
    simp only [Equiv.sumArrowEquivProdArrow_symm_apply_inl, Equiv.sumArrowEquivProdArrow_symm_apply_inr,
      Sum.elim_inl, Sum.elim_inr, bwt_sgn, if_true, Finset.prod_const_one, one_mul]
    congr 2
    funext i; cases i <;> rfl
  · intro u' _ hu'
    obtain ⟨i, hi⟩ : ∃ i, u' i ≠ u i := by
      by_contra h; push_neg at h; exact hu' (funext h)
    refine Finset.sum_eq_zero fun g _ => ?_
    rw [Fintype.prod_sum_type]
    simp only [Equiv.sumArrowEquivProdArrow_symm_apply_inl, Sum.elim_inl, bwt_sgn]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])]; simp
  · simp

theorem forrExp_eq {n : ℕ} (c : Finset (Bits n ⊕ Bits n) → ℝ) :
    forrExp (mlEval c) = (∑ f : Bits n → Bool,
      mlEval c (Sum.elim (fun x => sgnVal (f x)) (biasF (fun x => sgnVal (f x))))) / 2 ^ (2 ^ n) := by
  unfold forrExp
  congr 1
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [mlEval_sumElim_round]
  rfl

theorem unifExp_eq {n : ℕ} (c : Finset (Bits n ⊕ Bits n) → ℝ) :
    unifExp (mlEval c) = mlEval c 0 := by
  unfold unifExp
  rw [sum_cube_mlEval]
  simp only [Fintype.card_sum, Fintype.card_pi, Fintype.card_bool, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  rw [← two_mul]; field_simp



theorem sgnVal_sq (b : Bool) : sgnVal b * sgnVal b = 1 := by cases b <;> simp [sgnVal]

theorem chi_mul_self {n : ℕ} (u y : Bits n) : chi u y * chi u y = 1 := by
  unfold chi; rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun k _ => ?_
  split_ifs <;> simp [sgnVal_sq]

theorem abs_chi {n : ℕ} (u y : Bits n) : |chi u y| = 1 := by
  have h := chi_mul_self u y
  have : |chi u y| * |chi u y| = 1 := by rw [← abs_mul, h, abs_one]
  nlinarith [abs_nonneg (chi u y)]

theorem sum_chi_mul {n : ℕ} (u v : Bits n) :
    ∑ y : Bits n, chi u y * chi v y = if u = v then (2 : ℝ) ^ n else 0 := by
  unfold chi
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun k (b : Bool) => (if u k then sgnVal b else 1) * (if v k then sgnVal b else 1))]
  have hk : ∀ k, ∑ b : Bool, (if u k then sgnVal b else 1) * (if v k then sgnVal b else 1) =
      if u k = v k then 2 else 0 := by
    intro k
    cases u k <;> cases v k <;> simp [sgnVal] <;> norm_num
  simp_rw [hk]
  split_ifs with h
  · subst h; simp
  · obtain ⟨k, hk⟩ : ∃ k, u k ≠ v k := by
      by_contra h'; push_neg at h'; exact h (funext h')
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])



theorem continuous_mlEval {κ : Type*} [Fintype κ] (c : Finset κ → ℝ) : Continuous (mlEval c) := by
  unfold mlEval
  fun_prop

theorem continuous_trnc : Continuous trnc := by
  unfold trnc; fun_prop

theorem abs_trnc_le (z : ℝ) : |trnc z| ≤ 1 := by
  unfold trnc; rw [abs_le]; constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num) (min_le_left _ _)

theorem abs_rval_le {u : ℝ} (hu : |u| ≤ 1) (o : Option Bool) : |rval u o| ≤ 1 := by
  rcases o with _ | b
  · exact hu
  · cases b <;> simp [rval, sgnVal]

theorem abs_restr_le {κ : Type*} (ρ : κ → Option Bool) {u : κ → ℝ} (hu : ∀ i, |u i| ≤ 1) (i : κ) :
    |restr ρ u i| ≤ 1 := by
  rw [restr_eq_rval]; exact abs_rval_le (hu i) _

/-- Gaussian fooling at a point of the cube, via the restriction trick. -/
theorem fool_at_point (hGF : gaussianFoolingProp) : ∃ K : ℝ, 0 < K ∧
    ∀ (κ : Type) [Fintype κ] [Nonempty κ] [DecidableEq κ]
    (t : ℝ) (_ : 1 ≤ t) (δ : ℝ) (_ : 0 < δ) (_ : δ < 1)
    (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
    (Z : Ω → κ → ℝ) (_ : Measurable Z) (_ : IsGaussian (μ.map Z))
    (_ : ∀ i, ∫ ω, Z ω i ∂μ = 0)
    (_ : ∀ i, variance (fun ω => Z ω i) μ ≤ 1 / (8 * Real.log (Fintype.card κ / δ)))
    (_ : ∀ i j, i ≠ j → |covariance (fun ω => Z ω i) (fun ω => Z ω j) μ| ≤ δ)
    (c : Finset κ → ℝ)
    (_ : ∀ w : κ → Bool, mlEval c (fun i => sgnVal (w i)) = 1 ∨
      mlEval c (fun i => sgnVal (w i)) = -1)
    (_ : ∀ ρ : κ → Option Bool, fourierMass2 (fun z => mlEval c (restr ρ z)) ≤ t)
    (a : κ → ℝ) (_ : ∀ i, |a i| ≤ 1),
    |∫ ω, mlEval c (fun i => a i + (1 - |a i|) * trnc (Z ω i)) ∂μ - mlEval c a| ≤ K * δ * t := by
  obtain ⟨K, hK, H⟩ := hGF
  refine ⟨K, hK, ?_⟩
  intro κ _ _ _ t ht δ hδ hδ1 Ω _ μ _ Z hZ hG hmean hvar hcov c hBool hL12 a ha
  set W : (κ → Option Bool) → ℝ := fun ρ => ∏ i, rwt (a i) (ρ i) with hW
  have hWnn : ∀ ρ, 0 ≤ W ρ := fun ρ => Finset.prod_nonneg fun i _ => rwt_nonneg (ha i) _
  have hW1 : ∑ ρ, W ρ = 1 := sum_prod_weights _ (fun i => sum_rwt (a i))
  have hρ : ∀ ρ : κ → Option Bool,
      |∫ ω, mlEval c (restr ρ (fun i => trnc (Z ω i))) ∂μ - mlEval c (restr ρ 0)| ≤ K * δ * t := by
    intro ρ
    have h := H κ t ht δ hδ hδ1 Ω inferInstance μ inferInstance Z hZ hG hmean hvar hcov
      (restrCoef c ρ) (restr_hyps c hBool t hL12 ρ).1 (restr_hyps c hBool t hL12 ρ).2
    simpa only [mlEval_restrCoef] using h
  have hint : ∀ ρ : κ → Option Bool,
      Integrable (fun ω => mlEval c (restr ρ (fun i => trnc (Z ω i)))) μ := by
    intro ρ
    refine Integrable.of_bound ?_ 1 ?_
    · have : Continuous fun z : κ → ℝ => mlEval c (restr ρ (fun i => trnc (z i))) := by
        rw [show (fun z : κ → ℝ => mlEval c (restr ρ (fun i => trnc (z i)))) =
          fun z => mlEval c (fun i => rval (trnc (z i)) (ρ i)) by
            funext z; rw [restr_eq_rval]]
        refine (continuous_mlEval c).comp (continuous_pi fun i => ?_)
        rcases ρ i with _ | b
        · exact continuous_trnc.comp (continuous_apply i)
        · exact continuous_const
      exact (this.measurable.comp hZ).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun ω => ?_
      rw [Real.norm_eq_abs]
      exact abs_mlEval_le_one c hBool _ (abs_restr_le ρ (fun i => abs_trnc_le _))
  have hpt : ∀ ω, mlEval c (fun i => a i + (1 - |a i|) * trnc (Z ω i)) =
      ∑ ρ, W ρ * mlEval c (restr ρ (fun i => trnc (Z ω i))) := fun ω =>
    mlEval_restr_trick c a (fun i => trnc (Z ω i))
  have h0 : mlEval c a = ∑ ρ, W ρ * mlEval c (restr ρ 0) := by
    have := mlEval_restr_trick c a 0
    simp only [Pi.zero_apply, mul_zero, add_zero] at this
    exact this
  simp_rw [hpt]
  rw [integral_finset_sum _ (fun ρ _ => (hint ρ).const_mul _), h0, ← Finset.sum_sub_distrib]
  simp_rw [integral_const_mul, ← mul_sub]
  calc |∑ ρ, W ρ * (∫ ω, mlEval c (restr ρ (fun i => trnc (Z ω i))) ∂μ - mlEval c (restr ρ 0))|
      ≤ ∑ ρ, |W ρ * (∫ ω, mlEval c (restr ρ (fun i => trnc (Z ω i))) ∂μ - mlEval c (restr ρ 0))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ ρ, W ρ * (K * δ * t) := by
        refine Finset.sum_le_sum fun ρ _ => ?_
        rw [abs_mul, abs_of_nonneg (hWnn ρ)]
        exact mul_le_mul_of_nonneg_left (hρ ρ) (hWnn ρ)
    _ = K * δ * t := by rw [← Finset.sum_mul, hW1, one_mul]

end Pool.P0002
end

-- ===== pool module Pool.P0027.Gauss =====
section

open MeasureTheory ProbabilityTheory
open scoped NNReal Matrix

namespace Pool.P0027

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- the standard Gaussian product measure -/
noncomputable abbrev stdPi (ι : Type) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi (fun _ : ι => gaussianReal 0 1)

theorem stdPi_eq_map : stdPi ι = (stdGaussian (EuclideanSpace ℝ ι)).map
    (EuclideanSpace.equiv ι ℝ) := by
  rw [← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
  have h : ∀ f : (ι → ℝ) → (ι → ℝ), f = id → stdPi ι = (stdPi ι).map f := by
    rintro f rfl; simp
  exact h _ rfl

scoped instance isGaussian_stdPi : IsGaussian (stdPi ι) := by
  rw [stdPi_eq_map]; infer_instance

theorem memLp_coord (p : ℝ≥0) (i : ι) : MemLp (fun g : ι → ℝ => g i) p (stdPi ι) :=
  (memLp_id_gaussianReal p).comp_measurePreserving (measurePreserving_eval _ i)

theorem integral_coord (i : ι) : ∫ g, g i ∂(stdPi ι) = 0 := by
  have := integral_comp_eval (μ := fun _ : ι => gaussianReal 0 1) (i := i) (f := fun x : ℝ => x)
    aestronglyMeasurable_id
  simpa [integral_id_gaussianReal] using this

theorem cov_coord (i j : ι) :
    cov[fun g : ι → ℝ => g i, fun g => g j; stdPi ι] = if i = j then 1 else 0 := by
  split_ifs with h
  · subst h
    rw [covariance_self (measurable_pi_apply i).aemeasurable]
    have := variance_map (μ := stdPi ι) (X := id) (Y := fun g : ι → ℝ => g i)
      aemeasurable_id (measurable_pi_apply i).aemeasurable
    rw [(measurePreserving_eval (fun _ : ι => gaussianReal 0 1) i).map_eq] at this
    simp only [variance_id_gaussianReal, Function.id_comp] at this
    rw [← this]; simp
  · have hind := (iIndepFun_pi (μ := fun _ : ι => gaussianReal 0 1)
      (X := fun _ x => x) (fun _ => aemeasurable_id)).indepFun h
    exact hind.covariance_eq_zero (memLp_coord 2 i) (memLp_coord 2 j)

end Pool.P0027

namespace Pool.P0027

variable {ι : Type} [Fintype ι] [DecidableEq ι] {κ : Type} [Fintype κ]

theorem mulVec_apply' (A : Matrix κ ι ℝ) (g : ι → ℝ) (k : κ) :
    (A *ᵥ g) k = ∑ i, A k i * g i := rfl

theorem measurable_mulVec (A : Matrix κ ι ℝ) : Measurable fun g : ι → ℝ => A *ᵥ g :=
  (Matrix.mulVecLin A).continuous_of_finiteDimensional.measurable

theorem isGaussian_map_mulVec (A : Matrix κ ι ℝ) :
    IsGaussian ((stdPi ι).map fun g => A *ᵥ g) := by
  have : (fun g : ι → ℝ => A *ᵥ g) = ⇑(LinearMap.toContinuousLinearMap (Matrix.mulVecLin A)) := by
    funext g; rfl
  rw [this]; infer_instance

theorem memLp_mulVec (p : ℝ≥0) (A : Matrix κ ι ℝ) (k : κ) :
    MemLp (fun g : ι → ℝ => (A *ᵥ g) k) p (stdPi ι) := by
  simp_rw [mulVec_apply']
  exact memLp_finsetSum _ fun i _ => (memLp_coord p i).const_mul _

theorem integral_mulVec (A : Matrix κ ι ℝ) (k : κ) :
    ∫ g, (A *ᵥ g) k ∂(stdPi ι) = 0 := by
  simp_rw [mulVec_apply']
  rw [integral_finsetSum _ fun i _ => ((memLp_coord 1 i).integrable le_rfl).const_mul _]
  simp [integral_const_mul, integral_coord]

theorem cov_mulVec (A : Matrix κ ι ℝ) (k l : κ) :
    cov[fun g : ι → ℝ => (A *ᵥ g) k, fun g => (A *ᵥ g) l; stdPi ι] = ∑ i, A k i * A l i := by
  simp_rw [mulVec_apply']
  rw [covariance_fun_sum_fun_sum (fun i => (memLp_coord 2 i).const_mul _)
    (fun i => (memLp_coord 2 i).const_mul _)]
  simp_rw [covariance_const_mul_left, covariance_const_mul_right, cov_coord]
  simp

theorem var_mulVec (A : Matrix κ ι ℝ) (k : κ) :
    Var[fun g : ι → ℝ => (A *ᵥ g) k; stdPi ι] = ∑ i, A k i ^ 2 := by
  rw [← covariance_self (memLp_mulVec 2 A k).aemeasurable, cov_mulVec]
  simp [sq]

theorem map_mulVec_coord (A : Matrix κ ι ℝ) (k : κ) :
    (stdPi ι).map (fun g => (A *ᵥ g) k) = gaussianReal 0 (∑ i, A k i ^ 2).toNNReal := by
  set L : StrongDual ℝ (ι → ℝ) :=
    (ContinuousLinearMap.proj k).comp (LinearMap.toContinuousLinearMap (Matrix.mulVecLin A))
  have hL : (fun g : ι → ℝ => (A *ᵥ g) k) = ⇑L := by funext g; rfl
  rw [hL, IsGaussian.map_eq_gaussianReal, ← hL, integral_mulVec, var_mulVec]

end Pool.P0027
end

-- ===== pool module Pool.P0027.Step =====
section

open MeasureTheory ProbabilityTheory ForrWalk Pool.P0002
open scoped NNReal Matrix

namespace Pool.P0027

variable {n : ℕ}

noncomputable def sF (n : ℕ) : ℝ := Real.sqrt (epsF n * 2 ^ n)

noncomputable def qv (p : Bits n → ℝ) (j : Bits n) : ℝ := sF n * fhat p j

theorem biasF_eq (p : Bits n → ℝ) (j : Bits n) : biasF p j = trnc (qv p j) := rfl

noncomputable def Phi (c : Finset (Bits n ⊕ Bits n) → ℝ) (p : Bits n → ℝ) : ℝ :=
  mlEval c (Sum.elim p (biasF p))

noncomputable def stepF (σ : ℝ) (p g : Bits n → ℝ) : Bits n → ℝ :=
  fun i => p i + (1 - |p i|) * trnc (σ * g i)

noncomputable def Amat (σ : ℝ) (p : Bits n → ℝ) : Matrix (Bits n ⊕ Bits n) (Bits n) ℝ :=
  fun k i => match k with
    | Sum.inl i' => if i' = i then σ else 0
    | Sum.inr j => sF n / 2 ^ n * chi j i * (1 - |p i|) * σ / (1 - |qv p j|)

theorem trnc_of_abs_le {z : ℝ} (h : |z| ≤ 1) : trnc z = z := by
  unfold trnc; rw [abs_le] at h
  rw [min_eq_right h.2, max_eq_right h.1]

theorem Amat_inl (σ : ℝ) (p g : Bits n → ℝ) (i : Bits n) :
    (Amat σ p *ᵥ g) (Sum.inl i) = σ * g i := by
  rw [mulVec_apply']
  simp [Amat]

theorem Amat_inr (σ : ℝ) (p g : Bits n → ℝ) (j : Bits n) :
    (Amat σ p *ᵥ g) (Sum.inr j) =
      (∑ i, sF n / 2 ^ n * chi j i * (1 - |p i|) * σ * g i) / (1 - |qv p j|) := by
  rw [mulVec_apply', Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Amat]; ring

theorem qv_stepF (σ : ℝ) (p g : Bits n → ℝ) (hg : ∀ i, |σ * g i| ≤ 1) (j : Bits n)
    (hq : |qv p j| < 1) :
    qv (stepF σ p g) j = qv p j + (1 - |qv p j|) * (Amat σ p *ᵥ g) (Sum.inr j) := by
  have hne : 1 - |qv p j| ≠ 0 := by linarith
  rw [Amat_inr, mul_div_cancel₀ _ hne]
  unfold qv fhat stepF
  simp_rw [trnc_of_abs_le (hg _)]
  rw [Finset.sum_div, Finset.sum_div, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

end Pool.P0027

namespace Pool.P0027

variable {ι : Type} [Fintype ι] [DecidableEq ι] {κ : Type} [Fintype κ]

theorem tail_le (hGT : gaussianTailProp) {v : ℝ≥0} {s : ℝ} (hs : 0 < s) (hv : (v : ℝ) ≤ s) :
    (gaussianReal 0 v).real {x | 1 ≤ |x|} ≤ 2 * Real.exp (-1 / (2 * s)) := by
  rcases eq_or_ne v 0 with h0 | hpos
  · rw [h0, gaussianReal_zero_var, measureReal_def, Measure.dirac_apply' _
      (measurableSet_le measurable_const continuous_abs.measurable)]
    simp only [Set.indicator, Set.mem_setOf_eq, abs_zero]
    norm_num; positivity
  · have h := hGT.1 v (pos_iff_ne_zero.mpr hpos) 1 zero_le_one
    rw [measureReal_def]
    refine (ENNReal.toReal_le_of_le_ofReal (by positivity) h).trans ?_
    have hv0 : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hpos)
    have h2 : 1 / (2 * s) ≤ 1 / (2 * (v : ℝ)) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have h3 : -1 ^ 2 / (2 * (v : ℝ)) ≤ -1 / (2 * s) := by
      rw [one_pow, neg_div, neg_div]; linarith [h2]
    linarith [Real.exp_le_exp.mpr h3]

theorem tail_mulVec (hGT : gaussianTailProp) (A : Matrix κ ι ℝ) (k : κ) {s : ℝ} (hs : 0 < s)
    (hv : ∑ i, A k i ^ 2 ≤ s) :
    (stdPi ι).real {g | 1 ≤ |(A *ᵥ g) k|} ≤ 2 * Real.exp (-1 / (2 * s)) := by
  have hmeas : Measurable fun g : ι → ℝ => (A *ᵥ g) k :=
    (measurable_pi_apply k).comp (measurable_mulVec A)
  have : {g : ι → ℝ | 1 ≤ |(A *ᵥ g) k|} = (fun g => (A *ᵥ g) k) ⁻¹' {x | 1 ≤ |x|} := rfl
  rw [this, ← map_measureReal_apply hmeas (measurableSet_le measurable_const continuous_abs.measurable),
    map_mulVec_coord]
  refine tail_le hGT hs ?_
  rw [Real.coe_toNNReal _ (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  exact hv

end Pool.P0027

namespace Pool.P0027

variable {n : ℕ}


theorem sum_Amat_inl_left (σ : ℝ) (p : Bits n → ℝ) (i : Bits n) (k : Bits n ⊕ Bits n) :
    ∑ x, Amat σ p (Sum.inl i) x * Amat σ p k x = σ * Amat σ p k i := by
  simp [Amat]

theorem sum_Amat_inr_inr (σ : ℝ) (p : Bits n → ℝ) (j j' : Bits n) :
    ∑ x, Amat σ p (Sum.inr j) x * Amat σ p (Sum.inr j') x =
      σ ^ 2 * (sF n / 2 ^ n) ^ 2 * (∑ x, chi j x * chi j' x * (1 - |p x|) ^ 2) /
        ((1 - |qv p j|) * (1 - |qv p j'|)) := by
  simp only [Amat]
  rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  field_simp

theorem abs_qv_aux {q : ℝ} (hq : |q| ≤ 1 / 2) : 1 / 2 ≤ 1 - |q| := by linarith

/-- covariance/variance bounds for the step Gaussian -/
theorem Amat_cov_bound (σ : ℝ) (p : Bits n → ℝ) (hp : ∀ i, |p i| ≤ 1)
    (hq : ∀ j, |qv p j| ≤ 1 / 2) (sthr δ : ℝ)
    (hflat : ∀ j j', j ≠ j' → |∑ x, chi j x * chi j' x * (1 - |p x|) ^ 2| ≤ 2 ^ n * sthr)
    (h1 : 2 * σ ^ 2 * (sF n / 2 ^ n) ≤ δ) (h2 : 4 * σ ^ 2 * (sF n / 2 ^ n) ^ 2 * 2 ^ n * sthr ≤ δ)
    (hδ : 0 ≤ δ) (hσ : 0 ≤ σ) (hs : 0 ≤ sF n) :
    ∀ k l, k ≠ l → |∑ x, Amat σ p k x * Amat σ p l x| ≤ δ := by
  have hr : ∀ i, 0 ≤ 1 - |p i| ∧ 1 - |p i| ≤ 1 := fun i => ⟨by linarith [hp i], by linarith [abs_nonneg (p i)]⟩
  have hinr : ∀ i j, |Amat σ p (Sum.inr j) i| ≤ 2 * σ * (sF n / 2 ^ n) := by
    intro i j
    simp only [Amat]
    have hqj := abs_qv_aux (hq j)
    rw [abs_div, abs_of_pos (by linarith : (0:ℝ) < 1 - |qv p j|), div_le_iff₀ (by linarith)]
    rw [abs_mul, abs_mul, abs_mul, abs_chi, abs_of_nonneg (hr i).1, abs_of_nonneg hσ,
      abs_of_nonneg (div_nonneg hs (by positivity))]
    have h0 : 0 ≤ sF n / 2 ^ n := div_nonneg hs (by positivity)
    have hm := mul_le_mul_of_nonneg_left (hr i).2 (mul_nonneg h0 hσ)
    have hm2 := mul_le_mul_of_nonneg_left (by linarith : (1:ℝ) ≤ 2 * (1 - |qv p j|)) (mul_nonneg h0 hσ)
    calc sF n / 2 ^ n * 1 * (1 - |p i|) * σ = sF n / 2 ^ n * σ * (1 - |p i|) := by ring
      _ ≤ sF n / 2 ^ n * σ * 1 := hm
      _ ≤ sF n / 2 ^ n * σ * (2 * (1 - |qv p j|)) := hm2
      _ = 2 * σ * (sF n / 2 ^ n) * (1 - |qv p j|) := by ring
  intro k l hkl
  rcases k with i | j <;> rcases l with i' | j'
  · rw [sum_Amat_inl_left]; simp only [Amat]
    rw [if_neg (fun h => hkl (by rw [h]))]; simpa using hδ
  · rw [sum_Amat_inl_left, abs_mul, abs_of_nonneg hσ]
    calc σ * |Amat σ p (Sum.inr j') i| ≤ σ * (2 * σ * (sF n / 2 ^ n)) :=
          mul_le_mul_of_nonneg_left (hinr i j') hσ
      _ ≤ δ := by nlinarith
  · simp_rw [mul_comm (Amat σ p (Sum.inr j) _)]
    rw [sum_Amat_inl_left, abs_mul, abs_of_nonneg hσ]
    calc σ * |Amat σ p (Sum.inr j) i'| ≤ σ * (2 * σ * (sF n / 2 ^ n)) :=
          mul_le_mul_of_nonneg_left (hinr i' j) hσ
      _ ≤ δ := by nlinarith
  · have hjj : j ≠ j' := fun h => hkl (by rw [h])
    rw [sum_Amat_inr_inr]
    have hqj := abs_qv_aux (hq j)
    have hqj' := abs_qv_aux (hq j')
    have hden : 1 / 4 ≤ (1 - |qv p j|) * (1 - |qv p j'|) := by nlinarith
    have hdpos : 0 < (1 - |qv p j|) * (1 - |qv p j'|) := by nlinarith
    rw [abs_div, abs_of_pos hdpos, div_le_iff₀ hdpos, abs_mul,
      abs_of_nonneg (by positivity : (0:ℝ) ≤ σ ^ 2 * (sF n / 2 ^ n) ^ 2)]
    have hf := hflat j j' hjj
    have hA : 0 ≤ σ ^ 2 * (sF n / 2 ^ n) ^ 2 := by positivity
    calc σ ^ 2 * (sF n / 2 ^ n) ^ 2 * |∑ x, chi j x * chi j' x * (1 - |p x|) ^ 2|
        ≤ σ ^ 2 * (sF n / 2 ^ n) ^ 2 * (2 ^ n * sthr) := mul_le_mul_of_nonneg_left hf hA
      _ = (4 * σ ^ 2 * (sF n / 2 ^ n) ^ 2 * 2 ^ n * sthr) * (1 / 4) := by ring
      _ ≤ δ * ((1 - |qv p j|) * (1 - |qv p j'|)) := by
          apply mul_le_mul h2 hden (by norm_num) hδ

theorem Amat_var_bound (σ : ℝ) (p : Bits n → ℝ) (hp : ∀ i, |p i| ≤ 1)
    (hq : ∀ j, |qv p j| ≤ 1 / 2) (hv : 4 * (sF n / 2 ^ n) ^ 2 * 2 ^ n ≤ 1) :
    ∀ k, ∑ x, Amat σ p k x ^ 2 ≤ σ ^ 2 := by
  intro k
  rcases k with i | j
  · simp [Amat, sq]
  · have := sum_Amat_inr_inr σ p j j
    simp_rw [sq (Amat σ p (Sum.inr j) _)]
    rw [this]
    have hqj := abs_qv_aux (hq j)
    have hsum : ∑ x, chi j x * chi j x * (1 - |p x|) ^ 2 ≤ 2 ^ n := by
      calc ∑ x, chi j x * chi j x * (1 - |p x|) ^ 2 ≤ ∑ _x : Bits n, (1 : ℝ) := by
            refine Finset.sum_le_sum fun x _ => ?_
            rw [chi_mul_self, one_mul]
            have := hp x
            have h0 : 0 ≤ 1 - |p x| := by linarith
            nlinarith [abs_nonneg (p x)]
        _ = 2 ^ n := by simp
    have hden : 1 / 4 ≤ (1 - |qv p j|) * (1 - |qv p j|) := by nlinarith
    rw [div_le_iff₀ (by linarith)]
    have hA : 0 ≤ σ ^ 2 * (sF n / 2 ^ n) ^ 2 := by positivity
    calc σ ^ 2 * (sF n / 2 ^ n) ^ 2 * ∑ x, chi j x * chi j x * (1 - |p x|) ^ 2
        ≤ σ ^ 2 * (sF n / 2 ^ n) ^ 2 * 2 ^ n := mul_le_mul_of_nonneg_left hsum hA
      _ = σ ^ 2 * (4 * (sF n / 2 ^ n) ^ 2 * 2 ^ n) * (1 / 4) := by ring
      _ ≤ σ ^ 2 * 1 * ((1 - |qv p j|) * (1 - |qv p j|)) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hv (sq_nonneg σ)) hden (by norm_num)
            (by positivity)
      _ = _ := by ring

end Pool.P0027

namespace Pool.P0027

variable {n : ℕ}

theorem continuous_biasF : Continuous fun p : Bits n → ℝ => biasF p := by
  refine continuous_pi fun j => ?_
  unfold biasF fhat
  exact continuous_trnc.comp (by fun_prop)

theorem continuous_Phi (c : Finset (Bits n ⊕ Bits n) → ℝ) : Continuous (Phi c) := by
  unfold Phi
  refine (continuous_mlEval c).comp (continuous_pi fun k => ?_)
  rcases k with i | j
  · exact continuous_apply i
  · exact (continuous_apply j).comp continuous_biasF

theorem continuous_stepF (σ : ℝ) (p : Bits n → ℝ) : Continuous (stepF σ p) := by
  refine continuous_pi fun i => ?_
  unfold stepF
  exact continuous_const.add (continuous_const.mul (continuous_trnc.comp (by fun_prop)))

theorem abs_biasF_le (p : Bits n → ℝ) (j : Bits n) : |biasF p j| ≤ 1 := abs_trnc_le _

theorem abs_Phi_le (c : Finset (Bits n ⊕ Bits n) → ℝ)
    (hBool : ∀ w : (Bits n ⊕ Bits n) → Bool, mlEval c (fun i => sgnVal (w i)) = 1 ∨
      mlEval c (fun i => sgnVal (w i)) = -1) (p : Bits n → ℝ) (hp : ∀ i, |p i| ≤ 1) :
    |Phi c p| ≤ 1 := by
  refine abs_mlEval_le_one c hBool _ fun k => ?_
  rcases k with i | j
  · exact hp i
  · exact abs_biasF_le p j

theorem abs_affine_le {a u : ℝ} (ha : |a| ≤ 1) (hu : |u| ≤ 1) : |a + (1 - |a|) * u| ≤ 1 := by
  have h0 : 0 ≤ 1 - |a| := by linarith
  calc |a + (1 - |a|) * u| ≤ |a| + |(1 - |a|) * u| := abs_add_le _ _
    _ = |a| + (1 - |a|) * |u| := by rw [abs_mul, abs_of_nonneg h0]
    _ ≤ |a| + (1 - |a|) * 1 := by nlinarith
    _ = 1 := by ring

theorem abs_stepF_le (σ : ℝ) (p g : Bits n → ℝ) (hp : ∀ i, |p i| ≤ 1) (i : Bits n) :
    |stepF σ p g i| ≤ 1 := abs_affine_le (hp i) (abs_trnc_le _)

theorem phi_step_eq (c : Finset (Bits n ⊕ Bits n) → ℝ) (σ : ℝ) (p g : Bits n → ℝ)
    (hq : ∀ j, |qv p j| ≤ 1 / 2) (hZ : ∀ k, |(Amat σ p *ᵥ g) k| ≤ 1) :
    Phi c (stepF σ p g) = mlEval c (fun k => Sum.elim p (qv p) k +
      (1 - |Sum.elim p (qv p) k|) * trnc ((Amat σ p *ᵥ g) k)) := by
  unfold Phi
  congr 1
  funext k
  rcases k with i | j
  · simp only [Sum.elim_inl, Amat_inl]; rfl
  · simp only [Sum.elim_inr]
    have hg : ∀ i, |σ * g i| ≤ 1 := fun i => by simpa [Amat_inl] using hZ (Sum.inl i)
    rw [biasF_eq, qv_stepF σ p g hg j (by linarith [hq j]), trnc_of_abs_le (hZ (Sum.inr j)),
      trnc_of_abs_le (abs_affine_le (by linarith [hq j]) (hZ (Sum.inr j)))]

end Pool.P0027

namespace Pool.P0027

theorem step_bound (hGF : gaussianFoolingProp) (hGT : gaussianTailProp) : ∃ K : ℝ, 0 < K ∧
    ∀ (n : ℕ) (c : Finset (Bits n ⊕ Bits n) → ℝ)
    (_ : ∀ w : (Bits n ⊕ Bits n) → Bool, mlEval c (fun i => sgnVal (w i)) = 1 ∨
      mlEval c (fun i => sgnVal (w i)) = -1) (t : ℝ) (_ : 1 ≤ t)
    (_ : ∀ ρ : Bits n ⊕ Bits n → Option Bool, fourierMass2 (fun z => mlEval c (restr ρ z)) ≤ t)
    (σ sthr δ : ℝ) (_ : 0 < σ) (_ : 0 < δ) (_ : δ < 1)
    (_ : 2 * σ ^ 2 * (sF n / 2 ^ n) ≤ δ) (_ : 4 * σ ^ 2 * (sF n / 2 ^ n) ^ 2 * 2 ^ n * sthr ≤ δ)
    (_ : 4 * (sF n / 2 ^ n) ^ 2 * 2 ^ n ≤ 1)
    (_ : σ ^ 2 ≤ 1 / (8 * Real.log (Fintype.card (Bits n ⊕ Bits n) / δ)))
    (p : Bits n → ℝ) (_ : ∀ i, |p i| ≤ 1) (_ : ∀ j, |qv p j| ≤ 1 / 2)
    (_ : ∀ j j', j ≠ j' → |∑ x, chi j x * chi j' x * (1 - |p x|) ^ 2| ≤ 2 ^ n * sthr),
    |∫ g, Phi c (stepF σ p g) ∂(stdPi (Bits n)) - Phi c p| ≤
      K * δ * t + 4 * Fintype.card (Bits n ⊕ Bits n) * Real.exp (-1 / (2 * σ ^ 2)) := by
  obtain ⟨K, hK, H⟩ := fool_at_point hGF
  refine ⟨K, hK, ?_⟩
  intro n c hBool t ht hL12 σ sthr δ hσ hδ0 hδ1 h1 h2 hv hV p hp hq hflat
  set μ := stdPi (Bits n)
  set A := Amat σ p
  set a : Bits n ⊕ Bits n → ℝ := Sum.elim p (qv p) with ha_def
  have hs : 0 ≤ sF n := Real.sqrt_nonneg _
  have ha : ∀ k, |a k| ≤ 1 := by
    intro k; rcases k with i | j
    · exact hp i
    · simp only [ha_def, Sum.elim_inr]; linarith [hq j]
  set F : (Bits n → ℝ) → ℝ := fun g => mlEval c (fun k => a k + (1 - |a k|) * trnc ((A *ᵥ g) k))
    with hF
  -- fooling part
  have hvarA := Amat_var_bound σ p hp hq hv
  have hfool : |∫ g, F g ∂μ - mlEval c a| ≤ K * δ * t := by
    refine H (Bits n ⊕ Bits n) t ht δ hδ0 hδ1 (Bits n → ℝ) inferInstance μ inferInstance
      (fun g => A *ᵥ g) (measurable_mulVec A) (isGaussian_map_mulVec A) (integral_mulVec A)
      ?_ ?_ c hBool hL12 a ha
    · intro k; rw [var_mulVec]; exact (hvarA k).trans hV
    · intro k l hkl; rw [cov_mulVec]
      exact Amat_cov_bound σ p hp hq sthr δ hflat h1 h2 hδ0.le hσ.le hs k l hkl
  have hPa : Phi c p = mlEval c a := by
    unfold Phi; congr 1; funext k; rcases k with i | j
    · rfl
    · simp only [Sum.elim_inr, ha_def, biasF_eq]
      exact trnc_of_abs_le (by linarith [hq j])
  -- truncation part
  have hmeasZ : ∀ k, Measurable fun g : Bits n → ℝ => (A *ᵥ g) k :=
    fun k => (measurable_pi_apply k).comp (measurable_mulVec A)
  have hsetm : ∀ k, MeasurableSet {g : Bits n → ℝ | 1 ≤ |(A *ᵥ g) k|} :=
    fun k => measurableSet_le measurable_const (continuous_abs.measurable.comp (hmeasZ k))
  have hpt : ∀ g, |Phi c (stepF σ p g) - F g| ≤
      ∑ k, 2 * Set.indicator {g : Bits n → ℝ | 1 ≤ |(A *ᵥ g) k|} (fun _ => (1 : ℝ)) g := by
    intro g
    by_cases hZ : ∀ k, |(A *ᵥ g) k| ≤ 1
    · have he : Phi c (stepF σ p g) = F g := phi_step_eq c σ p g hq hZ
      rw [he, sub_self, abs_zero]
      exact Finset.sum_nonneg fun k _ =>
        mul_nonneg zero_le_two (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
    · push Not at hZ
      obtain ⟨k, hk⟩ := hZ
      have hb1 := abs_Phi_le c hBool _ (abs_stepF_le σ p g hp)
      have hb2 : |F g| ≤ 1 := abs_mlEval_le_one c hBool _ fun k => abs_affine_le (ha k) (abs_trnc_le _)
      have hterm : 2 ≤ 2 * Set.indicator {g : Bits n → ℝ | 1 ≤ |(A *ᵥ g) k|} (fun _ => (1 : ℝ)) g := by
        rw [Set.indicator_of_mem (show g ∈ {g : Bits n → ℝ | 1 ≤ |(A *ᵥ g) k|} from hk.le)]; norm_num
      have hsum := Finset.single_le_sum (f := fun k => 2 * Set.indicator
        {g : Bits n → ℝ | 1 ≤ |(A *ᵥ g) k|} (fun _ => (1 : ℝ)) g)
        (fun k _ => mul_nonneg zero_le_two (Set.indicator_nonneg (fun _ _ => zero_le_one) _))
        (Finset.mem_univ k)
      calc |Phi c (stepF σ p g) - F g| ≤ |Phi c (stepF σ p g)| + |F g| := abs_sub _ _
        _ ≤ 2 := by linarith
        _ ≤ _ := hterm.trans hsum
  have hintPhi : Integrable (fun g => Phi c (stepF σ p g)) μ := by
    refine Integrable.of_bound ((continuous_Phi c).comp (continuous_stepF σ p)).measurable.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun g => ?_)
    rw [Real.norm_eq_abs]; exact abs_Phi_le c hBool _ (abs_stepF_le σ p g hp)
  have hintF : Integrable F μ := by
    refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun g => ?_)
    · have hcont : Continuous (fun z : (Bits n ⊕ Bits n) → ℝ =>
          mlEval c (fun k => a k + (1 - |a k|) * trnc (z k))) := by
        refine (continuous_mlEval c).comp (continuous_pi fun k => ?_)
        exact continuous_const.add (continuous_const.mul (continuous_trnc.comp (continuous_apply k)))
      exact (hcont.measurable.comp (measurable_mulVec A)).aestronglyMeasurable
    · rw [Real.norm_eq_abs]
      exact abs_mlEval_le_one c hBool _ fun k => abs_affine_le (ha k) (abs_trnc_le _)
  have hind : ∀ k, Integrable (Set.indicator {g : Bits n → ℝ | 1 ≤ |(A *ᵥ g) k|} (fun _ => (1 : ℝ))) μ :=
    fun k => (integrable_const (1 : ℝ)).indicator (hsetm k)
  have htrunc : |∫ g, Phi c (stepF σ p g) ∂μ - ∫ g, F g ∂μ| ≤
      4 * Fintype.card (Bits n ⊕ Bits n) * Real.exp (-1 / (2 * σ ^ 2)) := by
    rw [← integral_sub hintPhi hintF]
    refine (abs_integral_le_integral_abs).trans ?_
    refine (integral_mono (hintPhi.sub hintF).abs
      (integrable_finset_sum _ fun k _ => (hind k).const_mul 2) hpt).trans ?_
    rw [integral_finset_sum _ fun k _ => (hind k).const_mul 2]
    have : ∀ k, ∫ g, 2 * Set.indicator {g : Bits n → ℝ | 1 ≤ |(A *ᵥ g) k|} (fun _ => (1 : ℝ)) g ∂μ
        ≤ 2 * (2 * Real.exp (-1 / (2 * σ ^ 2))) := by
      intro k
      rw [integral_const_mul, show (fun _ => (1:ℝ)) = (1 : (Bits n → ℝ) → ℝ) from rfl,
        integral_indicator_one (hsetm k)]
      gcongr
      exact tail_mulVec hGT A k (by positivity) (hvarA k)
    refine (Finset.sum_le_sum fun k _ => this k).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring_nf; rfl
  rw [hPa]
  calc |∫ g, Phi c (stepF σ p g) ∂μ - mlEval c a|
      ≤ |∫ g, Phi c (stepF σ p g) ∂μ - ∫ g, F g ∂μ| + |∫ g, F g ∂μ - mlEval c a| := abs_sub_le _ _ _
    _ ≤ _ := by linarith

end Pool.P0027
end

-- ===== pool module Pool.P0008.Walk1D =====
section

open ForrWalk MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Pool.P0008
open Pool.P0002 (continuous_trnc abs_trnc_le)

open Pool.P0002 in
theorem measurable_trnc : Measurable trnc := continuous_trnc.measurable

theorem trnc_neg (z : ℝ) : trnc (-z) = -trnc z := by
  unfold trnc
  rcases le_total z 1 with h1 | h1 <;> rcases le_total z (-1) with h2 | h2
  all_goals first
    | (rw [min_eq_right (by linarith), max_eq_left (by linarith), min_eq_right (by linarith),
          max_eq_right (by linarith)]; done)
    | skip
  all_goals
    simp only [min_def, max_def]
    split_ifs <;> linarith

theorem trnc_of_abs_le {z : ℝ} (h : |z| ≤ 1) : trnc z = z := by
  unfold trnc; have := abs_le.mp h
  rw [min_eq_right this.2, max_eq_right this.1]

/-- One step of the 1-D polarizing walk. -/
noncomputable def st1 (x ξ : ℝ) : ℝ := trnc x + (1 - |trnc x|) * trnc ξ

theorem continuous_st1 : Continuous (fun q : ℝ × ℝ => st1 q.1 q.2) := by
  unfold st1; have := continuous_trnc; fun_prop

theorem abs_st1_le (x ξ : ℝ) : |st1 x ξ| ≤ 1 := by
  unfold st1
  have h1 := abs_trnc_le x; have h2 := abs_trnc_le ξ
  calc |trnc x + (1 - |trnc x|) * trnc ξ| ≤ |trnc x| + |(1 - |trnc x|) * trnc ξ| := abs_add_le _ _
    _ = |trnc x| + (1 - |trnc x|) * |trnc ξ| := by
        rw [abs_mul, abs_of_nonneg (a := 1 - |trnc x|) (by linarith)]
    _ ≤ |trnc x| + (1 - |trnc x|) * 1 := by gcongr
    _ = 1 := by ring

theorem st1_neg (x ξ : ℝ) : st1 (-x) (-ξ) = -st1 x ξ := by
  unfold st1; rw [trnc_neg, trnc_neg, abs_neg]; ring

/-- Law of one coordinate of the walk after `k` steps (step variance `p`). -/
noncomputable def nu (p : ℝ≥0) : ℕ → Measure ℝ
  | 0 => Measure.dirac 0
  | k + 1 => ((nu p k).prod (gaussianReal 0 p)).map (fun q => st1 q.1 q.2)

theorem isProbabilityMeasure_nu (p : ℝ≥0) (k : ℕ) : IsProbabilityMeasure (nu p k) := by
  induction k with
  | zero => simp only [nu]; infer_instance
  | succ k ih =>
    simp only [nu]
    exact Measure.isProbabilityMeasure_map continuous_st1.measurable.aemeasurable

attribute [local instance] isProbabilityMeasure_nu

theorem nu_map_neg (p : ℝ≥0) (k : ℕ) : (nu p k).map (fun x => -x) = nu p k := by
  induction k with
  | zero => simp [nu, Measure.map_dirac' measurable_neg]
  | succ k ih =>
    simp only [nu]
    rw [Measure.map_map measurable_neg continuous_st1.measurable]
    have : (fun x : ℝ => -x) ∘ (fun q : ℝ × ℝ => st1 q.1 q.2) =
        (fun q : ℝ × ℝ => st1 q.1 q.2) ∘ (Prod.map (fun x : ℝ => -x) (fun x : ℝ => -x)) := by
      funext q; simp [st1_neg]
    rw [this, ← Measure.map_map continuous_st1.measurable (measurable_neg.prodMap measurable_neg),
      ← Measure.map_prod_map _ _ measurable_neg measurable_neg, ih, gaussianReal_map_neg, neg_zero]

theorem nu_ae_abs_le (p : ℝ≥0) (k : ℕ) : ∀ᵐ x ∂(nu p k), |x| ≤ 1 := by
  cases k with
  | zero => simp [nu]
  | succ k =>
    simp only [nu]
    rw [ae_map_iff continuous_st1.measurable.aemeasurable
      (measurableSet_le (continuous_abs.measurable) measurable_const)]
    exact Filter.Eventually.of_forall fun q => abs_st1_le _ _


theorem sqrt_one_sub_le {v : ℝ} (hv : |v| ≤ 1) : √(1 - v) ≤ 1 - v / 2 - 3 / 35 * v ^ 2 := by
  have h := abs_le.mp hv
  rw [Real.sqrt_le_iff]
  constructor
  · nlinarith
  · nlinarith [sq_nonneg v, sq_nonneg (v + 1), mul_nonneg (sq_nonneg v) (by linarith : 0 ≤ v + 1)]

theorem one_sub_abs_st1_le {x : ℝ} (hx : |x| ≤ 1) (ξ : ℝ) :
    1 - |st1 x ξ| ≤ (1 - |x|) * (1 - (if 0 ≤ x then 1 else -1) * trnc ξ) := by
  unfold st1; rw [trnc_of_abs_le hx]
  split_ifs with h
  · rw [abs_of_nonneg h]
    have := le_abs_self (x + (1 - x) * trnc ξ); nlinarith
  · push Not at h
    rw [abs_of_neg h]
    have := neg_abs_le (x + (1 - -x) * trnc ξ); nlinarith

theorem integral_trnc_gaussian (p : ℝ≥0) : ∫ ξ, trnc ξ ∂(gaussianReal 0 p) = 0 := by
  have h : ∫ ξ, trnc ξ ∂(gaussianReal 0 p) = ∫ ξ, trnc (-ξ) ∂(gaussianReal 0 p) := by
    have := integral_map (μ := gaussianReal 0 p) (φ := fun x : ℝ => -x) measurable_neg.aemeasurable
      (f := trnc) continuous_trnc.aestronglyMeasurable
    rw [gaussianReal_map_neg, neg_zero] at this
    exact this
  simp_rw [trnc_neg, integral_neg] at h
  linarith

theorem integrable_trnc_gaussian (p : ℝ≥0) {g : ℝ → ℝ} (hg : Continuous g) :
    Integrable (fun ξ => g (trnc ξ)) (gaussianReal 0 p) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hg.continuousOn
  refine Integrable.of_bound (hg.comp continuous_trnc).aestronglyMeasurable M
    (Filter.Eventually.of_forall fun ξ => hM _ ?_)
  exact Set.mem_Icc.mpr (abs_le.mp (abs_trnc_le ξ))

theorem integral_sq_gaussian (p : ℝ≥0) : ∫ ξ, ξ ^ 2 ∂(gaussianReal 0 p) = p := by
  have := variance_of_integral_eq_zero (μ := gaussianReal 0 p) (X := fun ξ => ξ)
    aemeasurable_id' (by simpa using integral_id_gaussianReal (μ := 0) (v := p))
  rw [← this, variance_fun_id_gaussianReal]

theorem tail_bound_small {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 100) :
    2 * p * (1 / Real.sqrt p + Real.sqrt p / 1) / Real.sqrt (2 * Real.pi) *
      Real.exp (-(1 ^ 2) / (2 * p)) ≤ 17 / 100 * p := by
  have hs : Real.sqrt p ≤ 1 / 10 := by
    rw [Real.sqrt_le_left (by norm_num)]; nlinarith
  have hs0 : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp0
  have hsq : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp0.le
  have hexp : Real.exp (-(1 ^ 2) / (2 * p)) ≤ 2 * p := by
    have h1 : Real.exp (1 / (2 * p)) ≥ 1 / (2 * p) := by
      have := Real.add_one_le_exp (1 / (2 * p)); linarith
    have h2 : Real.exp (-(1 ^ 2) / (2 * p)) = (Real.exp (1 / (2 * p)))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [h2]
    have h3 : 0 < 1 / (2 * p) := by positivity
    calc (Real.exp (1 / (2 * p)))⁻¹ ≤ (1 / (2 * p))⁻¹ := inv_anti₀ h3 h1
      _ = 2 * p := by field_simp
  have hpi : (5 / 2 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    nlinarith [Real.pi_gt_d2]
  have hA : 0 ≤ 2 * p * (1 / Real.sqrt p + Real.sqrt p / 1) := by positivity
  calc 2 * p * (1 / Real.sqrt p + Real.sqrt p / 1) / Real.sqrt (2 * Real.pi) *
        Real.exp (-(1 ^ 2) / (2 * p))
      ≤ 2 * p * (1 / Real.sqrt p + Real.sqrt p / 1) / (5 / 2) * (2 * p) := by
        gcongr
    _ = 8 / 5 * (Real.sqrt p ^ 2) * (Real.sqrt p + Real.sqrt p ^ 3) := by
        rw [hsq]; field_simp; rw [hsq]; ring
    _ ≤ 17 / 100 * p := by
        rw [hsq]
        have : Real.sqrt p + Real.sqrt p ^ 3 ≤ 101 / 1000 := by nlinarith
        nlinarith

theorem integral_trnc_sq_ge (hGT : gaussianTailProp) {p : ℝ≥0} (hp0 : 0 < p) (hp : (p : ℝ) ≤ 1 / 100) :
    83 / 100 * (p : ℝ) ≤ ∫ ξ, trnc ξ ^ 2 ∂(gaussianReal 0 p) := by
  set S : Set ℝ := {x | 1 ≤ |x|}
  have hS : MeasurableSet S := measurableSet_le measurable_const continuous_abs.measurable
  have htail := hGT.2 p hp0 1 one_pos
  have hint2 : Integrable (fun ξ : ℝ => ξ ^ 2) (gaussianReal 0 p) :=
    (memLp_id_gaussianReal 2).integrable_sq
  have hpt : ∀ ξ, ξ ^ 2 - S.indicator (fun ξ => ξ ^ 2) ξ ≤ trnc ξ ^ 2 := by
    intro ξ
    by_cases h : ξ ∈ S
    · rw [Set.indicator_of_mem h, sub_self]; positivity
    · rw [Set.indicator_of_notMem h]
      simp only [S, Set.mem_ofPred_eq, not_le] at h
      rw [trnc_of_abs_le h.le]; simp
  have h1 : ∫ ξ, (ξ ^ 2 - S.indicator (fun ξ => ξ ^ 2) ξ) ∂(gaussianReal 0 p) ≤
      ∫ ξ, trnc ξ ^ 2 ∂(gaussianReal 0 p) :=
    integral_mono (hint2.sub (hint2.indicator hS))
      (integrable_trnc_gaussian p (continuous_pow 2)) hpt
  rw [integral_sub hint2 (hint2.indicator hS), integral_indicator hS, integral_sq_gaussian] at h1
  have := tail_bound_small (p := p) hp0 hp
  linarith

theorem polar_step (hGT : gaussianTailProp) {p : ℝ≥0} (hp0 : 0 < p) (hp : (p : ℝ) ≤ 1 / 100)
    {x : ℝ} (hx : |x| ≤ 1) :
    ∫ ξ, √(1 - |st1 x ξ|) ∂(gaussianReal 0 p) ≤ (1 - p / 16) * √(1 - |x|) := by
  set s : ℝ := if 0 ≤ x then 1 else -1
  have hs : |s| = 1 := by simp only [s]; split_ifs <;> simp
  set a : ℝ := √(1 - |x|)
  have hpt : ∀ ξ, √(1 - |st1 x ξ|) ≤ a - a * s / 2 * trnc ξ - a * (3 / 35) * trnc ξ ^ 2 := by
    intro ξ
    have hv : |s * trnc ξ| ≤ 1 := by rw [abs_mul, hs, one_mul]; exact abs_trnc_le ξ
    calc √(1 - |st1 x ξ|) ≤ √((1 - |x|) * (1 - s * trnc ξ)) :=
          Real.sqrt_le_sqrt (one_sub_abs_st1_le hx ξ)
      _ = a * √(1 - s * trnc ξ) := Real.sqrt_mul (by linarith) _
      _ ≤ a * (1 - s * trnc ξ / 2 - 3 / 35 * (s * trnc ξ) ^ 2) := by
          gcongr; exact sqrt_one_sub_le hv
      _ = _ := by
          have : s ^ 2 = 1 := by rw [← sq_abs, hs]; norm_num
          rw [mul_pow, this, one_mul]; ring
  have i1 := integrable_trnc_gaussian p (g := fun u => u) continuous_id
  have i2 := integrable_trnc_gaussian p (g := fun u => u ^ 2) (continuous_pow 2)
  have hint : Integrable (fun ξ => a - a * s / 2 * trnc ξ - a * (3 / 35) * trnc ξ ^ 2)
      (gaussianReal 0 p) := ((integrable_const _).sub (i1.const_mul _)).sub (i2.const_mul _)
  have hint1 : Integrable (fun ξ => √(1 - |st1 x ξ|)) (gaussianReal 0 p) := by
    have hc : Continuous (fun u : ℝ => √(1 - |trnc x + (1 - |trnc x|) * u|)) := by fun_prop
    exact integrable_trnc_gaussian p hc
  calc ∫ ξ, √(1 - |st1 x ξ|) ∂(gaussianReal 0 p)
      ≤ ∫ ξ, (a - a * s / 2 * trnc ξ - a * (3 / 35) * trnc ξ ^ 2) ∂(gaussianReal 0 p) :=
        integral_mono hint1 hint hpt
    _ = a - a * s / 2 * (∫ ξ, trnc ξ ∂(gaussianReal 0 p)) -
          a * (3 / 35) * ∫ ξ, trnc ξ ^ 2 ∂(gaussianReal 0 p) := by
        have h1 := integral_sub (μ := gaussianReal 0 p) (f := fun ξ => a - a * s / 2 * trnc ξ)
          (g := fun ξ => a * (3 / 35) * trnc ξ ^ 2)
          ((integrable_const _).sub (i1.const_mul _)) (i2.const_mul _)
        have h2 := integral_sub (μ := gaussianReal 0 p) (f := fun _ => a)
          (g := fun ξ => a * s / 2 * trnc ξ) (integrable_const _) (i1.const_mul _)
        try simp only at h1 h2
        rw [h1, h2, integral_const, integral_const_mul, integral_const_mul]
        simp
    _ ≤ (1 - p / 16) * a := by
        rw [integral_trnc_gaussian, mul_zero, sub_zero]
        have := integral_trnc_sq_ge hGT hp0 hp
        have ha : 0 ≤ a := Real.sqrt_nonneg _
        nlinarith


theorem integrable_comp_st1 (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ] {G : ℝ → ℝ}
    (hG : Continuous G) : Integrable (fun q : ℝ × ℝ => G (st1 q.1 q.2)) μ := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hG.continuousOn
  refine Integrable.of_bound (hG.comp continuous_st1).aestronglyMeasurable M
    (Filter.Eventually.of_forall fun q => hM _ ?_)
  exact Set.mem_Icc.mpr (abs_le.mp (abs_st1_le _ _))

theorem integral_nu_succ (p : ℝ≥0) (k : ℕ) {G : ℝ → ℝ} (hG : Continuous G) :
    ∫ y, G y ∂(nu p (k + 1)) = ∫ x, ∫ ξ, G (st1 x ξ) ∂(gaussianReal 0 p) ∂(nu p k) := by
  simp only [nu]
  rw [integral_map continuous_st1.measurable.aemeasurable hG.aestronglyMeasurable]
  exact integral_prod _ (integrable_comp_st1 _ hG)

theorem polar_nu (hGT : gaussianTailProp) {p : ℝ≥0} (hp0 : 0 < p) (hp : (p : ℝ) ≤ 1 / 100)
    (k : ℕ) : ∫ x, √(1 - |x|) ∂(nu p k) ≤ (1 - p / 16) ^ k := by
  have hc : Continuous (fun x : ℝ => √(1 - |x|)) := by fun_prop
  induction k with
  | zero => simp [nu]
  | succ k ih =>
    rw [integral_nu_succ p k hc]
    have hq : (0 : ℝ) ≤ 1 - p / 16 := by
      have : (p : ℝ) / 16 ≤ 1 := by linarith
      linarith
    have hint : Integrable (fun x => √(1 - |x|)) (nu p k) := by
      refine Integrable.of_bound hc.aestronglyMeasurable 2 ?_
      filter_upwards [nu_ae_abs_le p k] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      calc √(1 - |x|) ≤ √4 := Real.sqrt_le_sqrt (by linarith [abs_nonneg x])
        _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    calc ∫ x, ∫ ξ, √(1 - |st1 x ξ|) ∂(gaussianReal 0 p) ∂(nu p k)
        ≤ ∫ x, (1 - p / 16) * √(1 - |x|) ∂(nu p k) := by
          refine integral_mono_ae ?_ (hint.const_mul _) ?_
          · exact (integrable_comp_st1 ((nu p k).prod (gaussianReal 0 p)) hc).integral_prod_left
          · filter_upwards [nu_ae_abs_le p k] with x hx
            exact polar_step hGT hp0 hp hx
      _ = (1 - p / 16) * ∫ x, √(1 - |x|) ∂(nu p k) := integral_const_mul _ _
      _ ≤ (1 - p / 16) * (1 - p / 16) ^ k := mul_le_mul_of_nonneg_left ih hq
      _ = (1 - p / 16) ^ (k + 1) := by ring

/-- `E(1 - |x_k|) ≤ (1 - p/16)^k`. -/
theorem polar_nu' (hGT : gaussianTailProp) {p : ℝ≥0} (hp0 : 0 < p) (hp : (p : ℝ) ≤ 1 / 100)
    (k : ℕ) : ∫ x, (1 - |x|) ∂(nu p k) ≤ (1 - p / 16) ^ k := by
  refine le_trans (integral_mono_ae ?_ ?_ ?_) (polar_nu hGT hp0 hp k)
  · refine Integrable.of_bound (by fun_prop) 2 ?_
    filter_upwards [nu_ae_abs_le p k] with x hx
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [abs_nonneg x]
  · refine Integrable.of_bound (by fun_prop) 2 ?_
    filter_upwards [nu_ae_abs_le p k] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    calc √(1 - |x|) ≤ √4 := Real.sqrt_le_sqrt (by linarith [abs_nonneg x])
      _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  · filter_upwards [nu_ae_abs_le p k] with x hx
    have h0 : 0 ≤ 1 - |x| := by linarith
    have h1 : 1 - |x| ≤ 1 := by linarith [abs_nonneg x]
    calc 1 - |x| = √(1 - |x|) * √(1 - |x|) := (Real.mul_self_sqrt h0).symm
      _ ≤ √(1 - |x|) * 1 := by
          gcongr; rw [Real.sqrt_le_one]; exact h1
      _ = _ := mul_one _

theorem integral_nu_id (p : ℝ≥0) (k : ℕ) : ∫ x, x ∂(nu p k) = 0 := by
  have h : ∫ x, x ∂(nu p k) = ∫ x, -x ∂(nu p k) := by
    have := integral_map (μ := nu p k) (φ := fun x : ℝ => -x) measurable_neg.aemeasurable
      (f := fun x => x) aestronglyMeasurable_id
    rw [nu_map_neg] at this
    exact this
  rw [integral_neg] at h
  linarith

end Pool.P0008
end

-- ===== pool module Pool.P0027.Chain =====
section

open MeasureTheory ProbabilityTheory ForrWalk Pool.P0002
open scoped NNReal Matrix

namespace Pool.P0027

variable {n : ℕ}

noncomputable def gpiP (n : ℕ) (p : ℝ≥0) : Measure (Bits n → ℝ) :=
  Measure.pi fun _ : Bits n => gaussianReal 0 p

noncomputable def eta (p : ℝ≥0) (n k : ℕ) : Measure (Bits n → ℝ) :=
  Measure.pi fun _ : Bits n => Pool.P0008.nu p k

scoped instance isProb_nu' (p : ℝ≥0) (k : ℕ) : IsProbabilityMeasure (Pool.P0008.nu p k) :=
  Pool.P0008.isProbabilityMeasure_nu p k

scoped instance isProb_eta (p : ℝ≥0) (n k : ℕ) : IsProbabilityMeasure (eta p n k) := by
  unfold eta; infer_instance

scoped instance isProb_gpiP (n : ℕ) (p : ℝ≥0) : IsProbabilityMeasure (gpiP n p) := by
  unfold gpiP; infer_instance

noncomputable def stF (p g : Bits n → ℝ) : Bits n → ℝ := fun i => Pool.P0008.st1 (p i) (g i)

theorem measurable_stF_uncurry :
    Measurable fun pg : (Bits n → ℝ) × (Bits n → ℝ) => stF pg.1 pg.2 := by
  refine measurable_pi_lambda _ fun i => ?_
  have h : Measurable fun pg : (Bits n → ℝ) × (Bits n → ℝ) => (pg.1 i, pg.2 i) :=
    ((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd)
  exact Pool.P0008.continuous_st1.measurable.comp h

theorem eta_succ (p : ℝ≥0) (n k : ℕ) :
    eta p n (k + 1) = ((eta p n k).prod (gpiP n p)).map
      fun pg : (Bits n → ℝ) × (Bits n → ℝ) => stF pg.1 pg.2 := by
  unfold eta gpiP
  simp only [Pool.P0008.nu]
  rw [← Measure.pi_map_pi (fun _ => Pool.P0008.continuous_st1.measurable.aemeasurable)]
  rw [← (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Bits n) (fun _ => Pool.P0008.nu p k)
    (fun _ => gaussianReal 0 p)).map_eq]
  rw [Measure.map_map measurable_stF_uncurry
    (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Bits n)).measurable]
  rfl

theorem integral_eta_succ (p : ℝ≥0) (k : ℕ) (F : (Bits n → ℝ) → ℝ) (hF : Measurable F) (B : ℝ)
    (hB : ∀ q, |F q| ≤ B) :
    ∫ q, F q ∂(eta p n (k + 1)) = ∫ q, (∫ g, F (stF q g) ∂(gpiP n p)) ∂(eta p n k) := by
  rw [eta_succ, integral_map measurable_stF_uncurry.aemeasurable hF.aestronglyMeasurable]
  rw [integral_prod]
  refine Integrable.of_bound (hF.comp measurable_stF_uncurry).aestronglyMeasurable B
    (Filter.Eventually.of_forall fun pg => ?_)
  rw [Real.norm_eq_abs]; exact hB _

theorem ae_eta (p : ℝ≥0) (k : ℕ) : ∀ᵐ q ∂(eta p n k), ∀ i, |q i| ≤ 1 := by
  unfold eta
  rw [Filter.eventually_all]
  intro i
  exact (measurePreserving_eval (fun _ : Bits n => Pool.P0008.nu p k) i).quasiMeasurePreserving.ae
    (Pool.P0008.nu_ae_abs_le p k)

/-- bridge: Gaussian of variance p = σ² as scaled standard Gaussian -/
theorem gpiP_eq_map (σ : ℝ) (hσ : 0 ≤ σ) :
    gpiP n (σ ^ 2).toNNReal = (stdPi (Bits n)).map (fun g i => σ * g i) := by
  unfold gpiP stdPi
  rw [Measure.pi_map_pi (fun _ => (measurable_const_mul σ).aemeasurable)]
  congr 1; funext i
  rw [gaussianReal_map_const_mul]
  congr 1
  · simp
  · ext; simp [Real.toNNReal_of_nonneg (sq_nonneg σ)]

theorem stF_eq_stepF (σ : ℝ) (q g : Bits n → ℝ) (hq : ∀ i, |q i| ≤ 1) :
    stF q (fun i => σ * g i) = stepF σ q g := by
  funext i
  unfold stF stepF Pool.P0008.st1
  rw [Pool.P0008.trnc_of_abs_le (hq i)]

theorem integral_stF_eq (σ : ℝ) (hσ : 0 ≤ σ) (F : (Bits n → ℝ) → ℝ) (hF : Measurable F)
    (q : Bits n → ℝ) (hq : ∀ i, |q i| ≤ 1) :
    ∫ g, F (stF q g) ∂(gpiP n (σ ^ 2).toNNReal) = ∫ g, F (stepF σ q g) ∂(stdPi (Bits n)) := by
  rw [gpiP_eq_map σ hσ, integral_map]
  · simp_rw [stF_eq_stepF σ q _ hq]
  · exact (measurable_pi_lambda _ fun i => (measurable_pi_apply i).const_mul σ).aemeasurable
  · have : Measurable fun g : Bits n → ℝ => stF q g :=
      measurable_stF_uncurry.comp (measurable_const.prodMk measurable_id)
    exact (hF.comp this).aestronglyMeasurable

end Pool.P0027
end

-- ===== pool module Pool.P0027.Hoeff =====
section

open MeasureTheory ProbabilityTheory ForrWalk Pool.P0002
open scoped NNReal Matrix

namespace Pool.P0027

variable {ι : Type} [Fintype ι]

theorem hoeff_one_sided (ν : Measure ℝ) [IsProbabilityMeasure ν] (h : ℝ → ℝ) (hm : Measurable h)
    (hb : ∀ᵐ x ∂ν, |h x| ≤ 1) (h0 : ∫ x, h x ∂ν = 0) (w : ι → ℝ) (hw : ∀ i, |w i| ≤ 1)
    {l : ℝ} (hl : 0 ≤ l) :
    (Measure.pi fun _ : ι => ν).real {q | l ≤ ∑ i, w i * h (q i)} ≤
      Real.exp (-l ^ 2 / (2 * Fintype.card ι)) := by
  have hind : iIndepFun (fun i (q : ι → ℝ) => w i * h (q i)) (Measure.pi fun _ : ι => ν) :=
    iIndepFun_pi (X := fun i x => w i * h x) fun i => (hm.const_mul (w i)).aemeasurable
  have hsub : ∀ i ∈ (Finset.univ : Finset ι),
      HasSubgaussianMGF (fun q : ι → ℝ => w i * h (q i)) 1 (Measure.pi fun _ : ι => ν) := by
    intro i _
    have hmp := measurePreserving_eval (fun _ : ι => ν) i
    have := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (μ := Measure.pi fun _ : ι => ν)
      (X := fun q : ι → ℝ => w i * h (q i)) (a := -1) (b := 1)
      ((hm.const_mul (w i)).comp (measurable_pi_apply i)).aemeasurable ?_ ?_
    · convert this using 1
      norm_num
    · have hb' := hmp.quasiMeasurePreserving.ae hb
      filter_upwards [hb'] with q hq
      have hwi := hw i
      rw [Set.mem_Icc, ← abs_le, abs_mul]
      nlinarith [abs_nonneg (w i), abs_nonneg (h (q i))]
    · rw [integral_const_mul]
      have := integral_comp_eval (μ := fun _ : ι => ν) (i := i) (f := h) hm.aestronglyMeasurable
      rw [this, h0, mul_zero]
  have := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind hsub hl
  simpa using this

theorem hoeff_two_sided (ν : Measure ℝ) [IsProbabilityMeasure ν] (h : ℝ → ℝ) (hm : Measurable h)
    (hb : ∀ᵐ x ∂ν, |h x| ≤ 1) (h0 : ∫ x, h x ∂ν = 0) (w : ι → ℝ) (hw : ∀ i, |w i| ≤ 1)
    {l : ℝ} (hl : 0 ≤ l) :
    (Measure.pi fun _ : ι => ν).real {q | l ≤ |∑ i, w i * h (q i)|} ≤
      2 * Real.exp (-l ^ 2 / (2 * Fintype.card ι)) := by
  have h1 := hoeff_one_sided ν h hm hb h0 w hw hl
  have h2 := hoeff_one_sided ν h hm hb h0 (fun i => -w i) (fun i => by rw [abs_neg]; exact hw i) hl
  have hsub : {q : ι → ℝ | l ≤ |∑ i, w i * h (q i)|} ⊆
      {q | l ≤ ∑ i, w i * h (q i)} ∪ {q | l ≤ ∑ i, -w i * h (q i)} := by
    intro q hq
    simp only [Set.mem_ofPred_eq] at hq
    simp only [Set.mem_union, Set.mem_ofPred_eq, neg_mul, Finset.sum_neg_distrib]
    rcases le_abs'.mp hq with h | h
    · right; linarith
    · left; exact h
  calc _ ≤ (Measure.pi fun _ : ι => ν).real ({q | l ≤ ∑ i, w i * h (q i)} ∪
        {q | l ≤ ∑ i, -w i * h (q i)}) := measureReal_mono hsub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ _ := by linarith

end Pool.P0027

namespace Pool.P0027

variable {n : ℕ}

def goodQ (q : Bits n → ℝ) : Prop := ∀ j, |qv q j| ≤ 1 / 2

def flatQ (sthr : ℝ) (q : Bits n → ℝ) : Prop :=
  ∀ j j', j ≠ j' → |∑ x, chi j x * chi j' x * (1 - |q x|) ^ 2| ≤ 2 ^ n * sthr

theorem qv_eq (q : Bits n → ℝ) (j : Bits n) :
    qv q j = sF n / 2 ^ n * ∑ i, chi j i * id (q i) := by
  unfold qv fhat; simp only [id]; ring

theorem overflow_bound (p : ℝ≥0) (k : ℕ) (hs : 0 < sF n) :
    (eta p n k).real {q | ¬ goodQ q} ≤
      2 ^ n * (2 * Real.exp (-(2 ^ n / (2 * sF n)) ^ 2 / (2 * 2 ^ n))) := by
  have hsub : {q : Bits n → ℝ | ¬ goodQ q} ⊆
      ⋃ j, {q | 2 ^ n / (2 * sF n) ≤ |∑ i, chi j i * id (q i)|} := by
    intro q hq
    simp only [goodQ, Set.mem_ofPred_eq, not_forall, not_le] at hq
    obtain ⟨j, hj⟩ := hq
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    refine ⟨j, ?_⟩
    rw [qv_eq, abs_mul, abs_of_pos (by positivity)] at hj
    rw [div_le_iff₀ (by positivity)]
    have : 0 < sF n / 2 ^ n := by positivity
    calc (2:ℝ) ^ n = 2 * (sF n / 2 ^ n) ^ (-1 : ℤ) * (1 / 2) * sF n := by
          rw [zpow_neg_one, inv_div]; field_simp
      _ ≤ _ := by
          rw [zpow_neg_one]
          have h2 : 1 / 2 * (sF n / 2 ^ n)⁻¹ ≤ |∑ i, chi j i * id (q i)| := by
            rw [← div_eq_mul_inv, div_le_iff₀ this]; linarith
          nlinarith
  refine (measureReal_mono hsub).trans ((measureReal_iUnion_fintype_le _).trans ?_)
  have hj : ∀ j : Bits n, (eta p n k).real {q | 2 ^ n / (2 * sF n) ≤ |∑ i, chi j i * id (q i)|} ≤
      2 * Real.exp (-(2 ^ n / (2 * sF n)) ^ 2 / (2 * 2 ^ n)) := by
    intro j
    have := hoeff_two_sided (Pool.P0008.nu p k) id measurable_id (Pool.P0008.nu_ae_abs_le p k)
      (Pool.P0008.integral_nu_id p k) (fun i => chi j i) (fun i => (abs_chi j i).le)
      (l := 2 ^ n / (2 * sF n)) (by positivity)
    simpa [eta] using this
  refine (Finset.sum_le_sum fun j _ => hj j).trans ?_
  simp

end Pool.P0027

namespace Pool.P0027

variable {n : ℕ}

theorem flat_bound (p : ℝ≥0) (k : ℕ) {sthr : ℝ} (hs : 0 ≤ sthr) :
    (eta p n k).real {q | ¬ flatQ sthr q} ≤
      (2 ^ n * 2 ^ n) * (2 * Real.exp (-(2 ^ n * sthr) ^ 2 / (2 * 2 ^ n))) := by
  set ν := Pool.P0008.nu p k
  set m : ℝ := ∫ y, (1 - |y|) ^ 2 ∂ν
  have hc : Continuous fun y : ℝ => (1 - |y|) ^ 2 := by fun_prop
  have hint : Integrable (fun y : ℝ => (1 - |y|) ^ 2) ν := by
    refine Integrable.of_bound hc.aestronglyMeasurable 1 ?_
    filter_upwards [Pool.P0008.nu_ae_abs_le p k] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h0 : 0 ≤ 1 - |y| := by linarith
    nlinarith [abs_nonneg y]
  have hm0 : 0 ≤ m := integral_nonneg fun y => sq_nonneg _
  have hm1 : m ≤ 1 := by
    have : m ≤ ∫ _y, (1 : ℝ) ∂ν := by
      refine integral_mono_ae hint (integrable_const _) ?_
      filter_upwards [Pool.P0008.nu_ae_abs_le p k] with y hy
      have h0 : 0 ≤ 1 - |y| := by linarith
      nlinarith [abs_nonneg y]
    simpa using this
  set h : ℝ → ℝ := fun y => (1 - |y|) ^ 2 - m
  have hb : ∀ᵐ y ∂ν, |h y| ≤ 1 := by
    filter_upwards [Pool.P0008.nu_ae_abs_le p k] with y hy
    have h0 : 0 ≤ 1 - |y| := by linarith
    have h1 : (1 - |y|) ^ 2 ≤ 1 := by nlinarith [abs_nonneg y]
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (1 - |y|)]
  have h0 : ∫ y, h y ∂ν = 0 := by
    simp only [h]; rw [integral_sub hint (integrable_const _)]; simp [m]
  have hdecomp : ∀ j j' : Bits n, j ≠ j' → ∀ q : Bits n → ℝ,
      ∑ x, chi j x * chi j' x * (1 - |q x|) ^ 2 = ∑ x, chi j x * chi j' x * h (q x) := by
    intro j j' hjj q
    have hsum : ∑ x, chi j x * chi j' x = 0 := by rw [sum_chi_mul, if_neg hjj]
    simp only [h, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, zero_mul, sub_zero]
  have hsub : {q : Bits n → ℝ | ¬ flatQ sthr q} ⊆
      ⋃ jj : Bits n × Bits n, {q | jj.1 ≠ jj.2 ∧
        2 ^ n * sthr ≤ |∑ x, (chi jj.1 x * chi jj.2 x) * h (q x)|} := by
    intro q hq
    simp only [flatQ, Set.mem_ofPred_eq, not_forall, not_le] at hq
    obtain ⟨j, j', hjj, hlt⟩ := hq
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨(j, j'), hjj, by rw [← hdecomp j j' hjj]; exact hlt.le⟩
  refine (measureReal_mono hsub).trans ((measureReal_iUnion_fintype_le _).trans ?_)
  have hj : ∀ jj : Bits n × Bits n, (eta p n k).real {q | jj.1 ≠ jj.2 ∧
      2 ^ n * sthr ≤ |∑ x, (chi jj.1 x * chi jj.2 x) * h (q x)|} ≤
      2 * Real.exp (-(2 ^ n * sthr) ^ 2 / (2 * 2 ^ n)) := by
    intro jj
    refine (measureReal_mono (s₂ := {q : Bits n → ℝ |
      2 ^ n * sthr ≤ |∑ x, (chi jj.1 x * chi jj.2 x) * h (q x)|}) (fun q hq => hq.2)).trans ?_
    have hw : ∀ x, |chi jj.1 x * chi jj.2 x| ≤ 1 := fun x => by
      rw [abs_mul, abs_chi, abs_chi, one_mul]
    have := hoeff_two_sided ν h (hc.measurable.sub measurable_const) hb h0
      (fun x => chi jj.1 x * chi jj.2 x) hw (l := 2 ^ n * sthr) (by positivity)
    simpa [eta] using this
  refine (Finset.sum_le_sum fun jj _ => hj jj).trans ?_
  simp

end Pool.P0027
end

-- ===== pool module Pool.P0027.Endpt =====
section

open MeasureTheory ProbabilityTheory ForrWalk Pool.P0002
 
open scoped NNReal Matrix

namespace Pool.P0027

theorem mlEval_left_round {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (c : Finset (α ⊕ β) → ℝ) (a : α → ℝ) (B : β → ℝ) :
    mlEval c (Sum.elim a B) =
      ∑ x : α → Bool, (∏ i, bwt (a i) (x i)) * mlEval c (Sum.elim (fun i => sgnVal (x i)) B) := by
  simp_rw [mlEval_sumElim_round c _ B, Finset.mul_sum]
  rw [mlEval_round, ← (Equiv.sumArrowEquivProdArrow α β Bool).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun g _ => ?_
  rw [Fintype.prod_sum_type]
  simp only [Equiv.sumArrowEquivProdArrow_symm_apply_inl, Equiv.sumArrowEquivProdArrow_symm_apply_inr,
    Sum.elim_inl, Sum.elim_inr]
  rw [← mul_assoc]
  congr 2
  funext k; cases k <;> rfl

theorem sum_prod_bwt_marg {α : Type*} [Fintype α] [DecidableEq α] (a : α → ℝ) (i : α)
    (f : Bool → ℝ) :
    ∑ x : α → Bool, (∏ k, bwt (a k) (x k)) * f (x i) = ∑ b, bwt (a i) b * f b := by
  have : ∀ x : α → Bool, (∏ k, bwt (a k) (x k)) * f (x i) =
      ∏ k, (bwt (a k) (x k) * if k = i then f (x k) else 1) := by
    intro x
    rw [Finset.prod_mul_distrib, Fintype.prod_ite_eq']
  simp_rw [this]
  rw [← Fintype.prod_sum (fun k b => bwt (a k) b * if k = i then f b else 1)]
  rw [Finset.prod_eq_single i]
  · simp
  · intro k _ hk; simp only [hk, if_false, mul_one]; exact sum_bwt _
  · simp

end Pool.P0027

namespace Pool.P0027

variable {n : ℕ}

theorem trnc_lip (a b : ℝ) : |trnc a - trnc b| ≤ |a - b| := by
  unfold trnc
  rw [max_comm (-1) (min 1 a), max_comm (-1) (min 1 b)]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  refine (abs_min_sub_min_le_max 1 a 1 b).trans ?_
  simp

noncomputable def Psi (c : Finset (Bits n ⊕ Bits n) → ℝ) (q : Bits n → ℝ) : ℝ :=
  ∑ x : Bits n → Bool, (∏ i, bwt (q i) (x i)) * Phi c (fun i => sgnVal (x i))

theorem marg_abs (a : ℝ) (ha : |a| ≤ 1) : ∑ b, bwt a b * |sgnVal b - a| = 1 - a ^ 2 := by
  have h := abs_le.mp ha
  have e1 : sgnVal true = -1 := rfl
  have e2 : sgnVal false = 1 := rfl
  rw [Fintype.sum_bool]; simp only [bwt, e1, e2]
  rw [abs_of_nonpos (by linarith : (-1:ℝ) - a ≤ 0), abs_of_nonneg (by linarith : (0:ℝ) ≤ 1 - a)]
  ring

theorem Psi_sub_Phi (c : Finset (Bits n ⊕ Bits n) → ℝ)
    (hBool : ∀ w : (Bits n ⊕ Bits n) → Bool, mlEval c (fun i => sgnVal (w i)) = 1 ∨
      mlEval c (fun i => sgnVal (w i)) = -1) (q : Bits n → ℝ) (hq : ∀ i, |q i| ≤ 1) :
    |Psi c q - Phi c q| ≤ 2 * sF n * ∑ i, (1 - |q i|) := by
  set π : (Bits n → Bool) → ℝ := fun x => ∏ i, bwt (q i) (x i) with hπ
  have hπ0 : ∀ x, 0 ≤ π x := fun x => Finset.prod_nonneg fun i _ => bwt_nonneg (hq i) _
  have hs : 0 ≤ sF n := Real.sqrt_nonneg _
  have hPhi : Phi c q = ∑ x, π x * mlEval c (Sum.elim (fun i => sgnVal (x i)) (biasF q)) :=
    mlEval_left_round c q (biasF q)
  have hsgn : ∀ x : Bits n → Bool, ∀ i, |sgnVal (x i)| ≤ 1 := fun x i => by
    cases x i <;> simp [sgnVal]
  have hpt : ∀ x : Bits n → Bool,
      |Phi c (fun i => sgnVal (x i)) - mlEval c (Sum.elim (fun i => sgnVal (x i)) (biasF q))| ≤
        ∑ _j : Bits n, sF n / 2 ^ n * ∑ i, |sgnVal (x i) - q i| := by
    intro x
    unfold Phi
    refine (mlEval_lip c hBool (Sum.elim (fun i => sgnVal (x i)) (biasF fun i => sgnVal (x i)))
      (Sum.elim (fun i => sgnVal (x i)) (biasF q)) ?_ ?_).trans ?_
    · intro k; rcases k with i | j
      · exact hsgn x i
      · exact abs_biasF_le _ j
    · intro k; rcases k with i | j
      · exact hsgn x i
      · exact abs_biasF_le _ j
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, sub_self, abs_zero, Finset.sum_const_zero, zero_add]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [biasF_eq, biasF_eq]
    refine (trnc_lip _ _).trans ?_
    rw [qv_eq, qv_eq, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [id, id, ← mul_sub, abs_mul, abs_chi, one_mul]
  calc |Psi c q - Phi c q|
      = |∑ x, π x * (Phi c (fun i => sgnVal (x i)) -
          mlEval c (Sum.elim (fun i => sgnVal (x i)) (biasF q)))| := by
        rw [hPhi]; unfold Psi; rw [← Finset.sum_sub_distrib]; simp_rw [mul_sub]; rfl
    _ ≤ ∑ x, π x * ∑ _j : Bits n, sF n / 2 ^ n * ∑ i, |sgnVal (x i) - q i| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
        rw [abs_mul, abs_of_nonneg (hπ0 x)]
        exact mul_le_mul_of_nonneg_left (hpt x) (hπ0 x)
    _ = ∑ _j : Bits n, sF n / 2 ^ n * ∑ i, ∑ x, π x * |sgnVal (x i) - q i| := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => ?_
        ring
    _ = ∑ _j : Bits n, sF n / 2 ^ n * ∑ i, (1 - q i ^ 2) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hπ, sum_prod_bwt_marg q i (fun b => |sgnVal b - q i|), marg_abs _ (hq i)]
    _ = sF n * ∑ i, (1 - q i ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        simp only [Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]
        push_cast
        field_simp
    _ ≤ sF n * ∑ i, 2 * (1 - |q i|) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) hs
        have := hq i
        rw [← sq_abs]
        nlinarith [abs_nonneg (q i)]
    _ = 2 * sF n * ∑ i, (1 - |q i|) := by rw [← Finset.mul_sum]; ring

end Pool.P0027

namespace Pool.P0027

variable {n : ℕ}

theorem integral_bwt (p : ℝ≥0) (k : ℕ) (b : Bool) :
    ∫ y, bwt y b ∂(Pool.P0008.nu p k) = 1 / 2 := by
  have hint : Integrable (fun y : ℝ => y) (Pool.P0008.nu p k) := by
    refine Integrable.of_bound measurable_id.aestronglyMeasurable 1 ?_
    filter_upwards [Pool.P0008.nu_ae_abs_le p k] with y hy
    simpa using hy
  unfold bwt
  rw [integral_div, integral_add (integrable_const _) (hint.const_mul _), integral_const_mul,
    Pool.P0008.integral_nu_id]
  simp

theorem integral_Psi (c : Finset (Bits n ⊕ Bits n) → ℝ) (p : ℝ≥0) (k : ℕ) :
    ∫ q, Psi c q ∂(eta p n k) = forrExp (mlEval c) := by
  unfold Psi
  have hint : ∀ x : Bits n → Bool, Integrable (fun q : Bits n → ℝ =>
      (∏ i, bwt (q i) (x i)) * Phi c (fun i => sgnVal (x i))) (eta p n k) := by
    intro x
    refine Integrable.mul_const ?_ _
    refine Integrable.of_bound ?_ 1 ?_
    · refine Continuous.aestronglyMeasurable ?_
      unfold bwt; fun_prop
    · filter_upwards [ae_eta p k] with q hq
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun i _ => bwt_nonneg (hq i) _)]
      refine Finset.prod_le_one (fun i _ => bwt_nonneg (hq i) _) fun i _ => ?_
      have := abs_le.mp (hq i)
      cases x i <;> simp [bwt, sgnVal] <;> linarith
  rw [integral_finset_sum _ fun x _ => hint x]
  simp_rw [integral_mul_const]
  have hprod : ∀ x : Bits n → Bool, ∫ q, ∏ i, bwt (q i) (x i) ∂(eta p n k) = (1 / 2) ^ (2 ^ n) := by
    intro x
    unfold eta
    rw [integral_fintype_prod_eq_prod (f := fun i y => bwt y (x i))]
    simp [integral_bwt]
  simp_rw [hprod]
  rw [forrExp_eq, ← Finset.mul_sum, div_eq_inv_mul, mul_one, inv_pow, div_eq_inv_mul]; rfl

theorem integral_eta_zero (p : ℝ≥0) (F : (Bits n → ℝ) → ℝ) :
    ∫ q, F q ∂(eta p n 0) = F 0 := by
  have hae : ∀ᵐ q ∂(eta p n 0), q = 0 := by
    have : ∀ᵐ q ∂(eta p n 0), ∀ i, q i = 0 := by
      unfold eta
      rw [Filter.eventually_all]
      intro i
      have h0 : ∀ᵐ y ∂(Pool.P0008.nu p 0), y = 0 := by
        simp only [Pool.P0008.nu]; rw [ae_dirac_eq]; exact Filter.eventually_pure.mpr rfl
      exact (measurePreserving_eval (fun _ : Bits n => Pool.P0008.nu p 0) i).quasiMeasurePreserving.ae
        (p := fun y : ℝ => y = 0) h0
    filter_upwards [this] with q hq
    funext i; exact hq i
  rw [integral_congr_ae (hae.mono fun q hq => by rw [hq] : (fun q => F q) =ᵐ[eta p n 0] fun _ => F 0)]
  simp

end Pool.P0027
end

-- ===== pool module Pool.P0027.Final =====
section

open MeasureTheory ProbabilityTheory ForrWalk Pool.P0002
 
open scoped NNReal Matrix

namespace Pool.P0027

variable {n : ℕ}

theorem continuous_qv (j : Bits n) : Continuous fun q : Bits n → ℝ => qv q j := by
  unfold qv fhat; fun_prop

theorem measurableSet_goodQ : MeasurableSet {q : Bits n → ℝ | goodQ q} := by
  have : {q : Bits n → ℝ | goodQ q} = ⋂ j, {q | |qv q j| ≤ 1 / 2} := by
    ext q; simp [goodQ]
  rw [this]
  exact MeasurableSet.iInter fun j =>
    measurableSet_le ((continuous_qv j).abs.measurable) measurable_const

theorem measurableSet_flatQ (sthr : ℝ) : MeasurableSet {q : Bits n → ℝ | flatQ sthr q} := by
  have : {q : Bits n → ℝ | flatQ sthr q} = ⋂ j, ⋂ j', {q | j ≠ j' →
      |∑ x, chi j x * chi j' x * (1 - |q x|) ^ 2| ≤ 2 ^ n * sthr} := by
    ext q; simp [flatQ]
  rw [this]
  refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun j' => ?_
  by_cases h : j = j'
  · simp [h]
  · simp only [ne_eq, h, not_false_eq_true, forall_const]
    exact measurableSet_le (by fun_prop) measurable_const

noncomputable def PhiT (c : Finset (Bits n ⊕ Bits n) → ℝ) (q : Bits n → ℝ) : ℝ :=
  Phi c (fun i => trnc (q i))

theorem PhiT_eq (c : Finset (Bits n ⊕ Bits n) → ℝ) (q : Bits n → ℝ) (hq : ∀ i, |q i| ≤ 1) :
    PhiT c q = Phi c q := by
  unfold PhiT; congr 1; funext i; exact trnc_of_abs_le (hq i)

theorem continuous_PhiT (c : Finset (Bits n ⊕ Bits n) → ℝ) : Continuous (PhiT c) :=
  (continuous_Phi c).comp (continuous_pi fun i => continuous_trnc.comp (continuous_apply i))

theorem abs_PhiT_le (c : Finset (Bits n ⊕ Bits n) → ℝ)
    (hBool : ∀ w : (Bits n ⊕ Bits n) → Bool, mlEval c (fun i => sgnVal (w i)) = 1 ∨
      mlEval c (fun i => sgnVal (w i)) = -1) (q : Bits n → ℝ) : |PhiT c q| ≤ 1 :=
  abs_Phi_le c hBool _ fun i => abs_trnc_le _

theorem integral_Phi_eq_PhiT (c : Finset (Bits n ⊕ Bits n) → ℝ) (p : ℝ≥0) (k : ℕ) :
    ∫ q, Phi c q ∂(eta p n k) = ∫ q, PhiT c q ∂(eta p n k) :=
  integral_congr_ae ((ae_eta p k).mono fun q hq => (PhiT_eq c q hq).symm)

theorem abs_stF_le (q g : Bits n → ℝ) (i : Bits n) : |stF q g i| ≤ 1 :=
  Pool.P0008.abs_st1_le _ _

end Pool.P0027

namespace Pool.P0027

variable {n : ℕ}

theorem one_step (c : Finset (Bits n ⊕ Bits n) → ℝ)
    (hBool : ∀ w : (Bits n ⊕ Bits n) → Bool, mlEval c (fun i => sgnVal (w i)) = 1 ∨
      mlEval c (fun i => sgnVal (w i)) = -1) (σ sthr E0 : ℝ) (hσ : 0 ≤ σ) (hE0 : 0 ≤ E0)
    (hstep : ∀ q : Bits n → ℝ, (∀ i, |q i| ≤ 1) → goodQ q → flatQ sthr q →
      |∫ g, Phi c (stepF σ q g) ∂(stdPi (Bits n)) - Phi c q| ≤ E0) (k : ℕ) :
    |∫ q, Phi c q ∂(eta (σ ^ 2).toNNReal n (k + 1)) - ∫ q, Phi c q ∂(eta (σ ^ 2).toNNReal n k)| ≤
      E0 + 2 * ((eta (σ ^ 2).toNNReal n k).real {q | ¬ goodQ q} +
        (eta (σ ^ 2).toNNReal n k).real {q | ¬ flatQ sthr q}) := by
  set p := (σ ^ 2).toNNReal
  set η := eta p n k
  set μ := gpiP n p
  have hPm := (continuous_PhiT c).measurable
  rw [integral_Phi_eq_PhiT, integral_Phi_eq_PhiT,
    integral_eta_succ p k (PhiT c) hPm 1 (abs_PhiT_le c hBool)]
  set G : (Bits n → ℝ) → ℝ := fun q => ∫ g, PhiT c (stF q g) ∂μ with hG
  have hprodint : Integrable (fun qg : (Bits n → ℝ) × (Bits n → ℝ) => PhiT c (stF qg.1 qg.2))
      (η.prod μ) := by
    refine Integrable.of_bound (hPm.comp measurable_stF_uncurry).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun qg => ?_)
    rw [Real.norm_eq_abs]; exact abs_PhiT_le c hBool _
  have hGint : Integrable G η := hprodint.integral_prod_left
  have hPint : Integrable (PhiT c) η :=
    Integrable.of_bound hPm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun q => by
      rw [Real.norm_eq_abs]; exact abs_PhiT_le c hBool _)
  have hGle : ∀ q, |G q| ≤ 1 := by
    intro q
    have := norm_integral_le_of_norm_le_const (μ := μ) (f := fun g => PhiT c (stF q g)) (C := 1)
      (Filter.Eventually.of_forall fun g => by rw [Real.norm_eq_abs]; exact abs_PhiT_le c hBool _)
    simpa using this
  set B1 := {q : Bits n → ℝ | ¬ goodQ q}
  set B2 := {q : Bits n → ℝ | ¬ flatQ sthr q}
  have hB1 : MeasurableSet B1 := measurableSet_goodQ.compl
  have hB2 : MeasurableSet B2 := (measurableSet_flatQ sthr).compl
  have hpt : ∀ᵐ q ∂η, |G q - PhiT c q| ≤
      E0 + 2 * Set.indicator B1 (1 : (Bits n → ℝ) → ℝ) q + 2 * Set.indicator B2 1 q := by
    filter_upwards [ae_eta p k] with q hq
    have hi1 : 0 ≤ Set.indicator B1 (1 : (Bits n → ℝ) → ℝ) q :=
      Set.indicator_nonneg (fun _ _ => zero_le_one) _
    have hi2 : 0 ≤ Set.indicator B2 (1 : (Bits n → ℝ) → ℝ) q :=
      Set.indicator_nonneg (fun _ _ => zero_le_one) _
    by_cases hg : goodQ q
    · by_cases hf : flatQ sthr q
      · have e1 : G q = ∫ g, Phi c (stepF σ q g) ∂(stdPi (Bits n)) := by
          rw [hG]
          have : (fun g => PhiT c (stF q g)) = fun g => Phi c (stF q g) := by
            funext g; exact PhiT_eq c _ (abs_stF_le q g)
          simp only [this]
          exact integral_stF_eq σ hσ (Phi c) (continuous_Phi c).measurable q hq
        rw [e1, PhiT_eq c q hq]
        linarith [hstep q hq hg hf]
      · have : Set.indicator B2 (1 : (Bits n → ℝ) → ℝ) q = 1 :=
          Set.indicator_of_mem (show q ∈ B2 from hf) _
        have := abs_sub (G q) (PhiT c q)
        linarith [hGle q, abs_PhiT_le c hBool q]
    · have : Set.indicator B1 (1 : (Bits n → ℝ) → ℝ) q = 1 :=
        Set.indicator_of_mem (show q ∈ B1 from hg) _
      have := abs_sub (G q) (PhiT c q)
      linarith [hGle q, abs_PhiT_le c hBool q]
  have hi1 : Integrable (Set.indicator B1 (1 : (Bits n → ℝ) → ℝ)) η :=
    (integrable_const (1:ℝ)).indicator hB1
  have hi2 : Integrable (Set.indicator B2 (1 : (Bits n → ℝ) → ℝ)) η :=
    (integrable_const (1:ℝ)).indicator hB2
  have hRint : Integrable (fun q => E0 + 2 * Set.indicator B1 (1 : (Bits n → ℝ) → ℝ) q +
      2 * Set.indicator B2 (1 : (Bits n → ℝ) → ℝ) q) η :=
    ((integrable_const E0).add (hi1.const_mul 2)).add (hi2.const_mul 2)
  have hI : ∫ q, (E0 + 2 * Set.indicator B1 (1 : (Bits n → ℝ) → ℝ) q +
      2 * Set.indicator B2 (1 : (Bits n → ℝ) → ℝ) q) ∂η = E0 + 2 * (η.real B1 + η.real B2) := by
    have ha : Integrable (fun q => E0 + 2 * Set.indicator B1 (1 : (Bits n → ℝ) → ℝ) q) η :=
      (integrable_const E0).add (hi1.const_mul 2)
    have hb : Integrable (fun q => 2 * Set.indicator B2 (1 : (Bits n → ℝ) → ℝ) q) η :=
      hi2.const_mul 2
    have hc : Integrable (fun q => 2 * Set.indicator B1 (1 : (Bits n → ℝ) → ℝ) q) η :=
      hi1.const_mul 2
    rw [integral_add ha hb, integral_add (integrable_const E0) hc, integral_const_mul,
      integral_const_mul, integral_indicator_one hB1, integral_indicator_one hB2]
    simp; ring
  rw [← integral_sub hGint hPint]
  refine (abs_integral_le_integral_abs).trans ?_
  refine (integral_mono_ae (hGint.sub hPint).abs hRint hpt).trans ?_
  rw [hI]

end Pool.P0027

namespace Pool.P0027

variable {n : ℕ}

theorem integrable_Psi (c : Finset (Bits n ⊕ Bits n) → ℝ) (p : ℝ≥0) (k : ℕ) :
    Integrable (Psi c) (eta p n k) := by
  unfold Psi
  refine integrable_finsetSum _ fun x _ => ?_
  refine Integrable.mul_const ?_ _
  refine Integrable.of_bound ?_ 1 ?_
  · refine Continuous.aestronglyMeasurable ?_
    unfold bwt; fun_prop
  · filter_upwards [ae_eta p k] with q hq
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun i _ => bwt_nonneg (hq i) _)]
    refine Finset.prod_le_one (fun i _ => bwt_nonneg (hq i) _) fun i _ => ?_
    have := abs_le.mp (hq i)
    cases x i <;> simp [bwt, sgnVal] <;> linarith

theorem integrable_Phi (c : Finset (Bits n ⊕ Bits n) → ℝ)
    (hBool : ∀ w : (Bits n ⊕ Bits n) → Bool, mlEval c (fun i => sgnVal (w i)) = 1 ∨
      mlEval c (fun i => sgnVal (w i)) = -1) (p : ℝ≥0) (k : ℕ) :
    Integrable (Phi c) (eta p n k) :=
  Integrable.of_bound (continuous_Phi c).aestronglyMeasurable 1 (by
    filter_upwards [ae_eta p k] with q hq
    rw [Real.norm_eq_abs]; exact abs_Phi_le c hBool q hq)

theorem endpoint (hGT : gaussianTailProp) (c : Finset (Bits n ⊕ Bits n) → ℝ)
    (hBool : ∀ w : (Bits n ⊕ Bits n) → Bool, mlEval c (fun i => sgnVal (w i)) = 1 ∨
      mlEval c (fun i => sgnVal (w i)) = -1) {p : ℝ≥0} (hp0 : 0 < p) (hp : (p : ℝ) ≤ 1 / 100)
    (m : ℕ) :
    |forrExp (mlEval c) - ∫ q, Phi c q ∂(eta p n m)| ≤ 2 * sF n * 2 ^ n * (1 - p / 16) ^ m := by
  rw [← integral_Psi c p m, ← integral_sub (integrable_Psi c p m) (integrable_Phi c hBool p m)]
  have hs : 0 ≤ sF n := Real.sqrt_nonneg _
  have hint1 : ∀ i : Bits n, Integrable (fun q : Bits n → ℝ => 1 - |q i|) (eta p n m) := by
    intro i
    refine Integrable.of_bound
      ((continuous_const.sub (continuous_apply i).abs).aestronglyMeasurable) 2 ?_
    filter_upwards [ae_eta p m] with q hq
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [abs_nonneg (q i), hq i]
  refine (abs_integral_le_integral_abs).trans ?_
  refine (integral_mono_ae ((integrable_Psi c p m).sub (integrable_Phi c hBool p m)).abs
    ((integrable_finsetSum (Finset.univ : Finset (Bits n)) fun i _ => hint1 i).const_mul
      (2 * sF n)) ?_).trans ?_
  · filter_upwards [ae_eta p m] with q hq
    exact Psi_sub_Phi c hBool q hq
  rw [integral_const_mul, integral_finsetSum _ fun i _ => hint1 i]
  have hi : ∀ i : Bits n, ∫ q, (1 - |q i|) ∂(eta p n m) = ∫ y, (1 - |y|) ∂(Pool.P0008.nu p m) := by
    intro i
    unfold eta
    exact integral_comp_eval (μ := fun _ : Bits n => Pool.P0008.nu p m) (i := i)
      (f := fun y => 1 - |y|) (by fun_prop)
  simp_rw [hi]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hpol := Pool.P0008.polar_nu' hGT hp0 hp m
  have hcard : ((Fintype.card (Bits n) : ℕ) : ℝ) = 2 ^ n := by simp
  rw [hcard]
  have : 0 ≤ 2 * sF n * 2 ^ n := by positivity
  calc 2 * sF n * (2 ^ n * ∫ y, (1 - |y|) ∂(Pool.P0008.nu p m))
      = (2 * sF n * 2 ^ n) * ∫ y, (1 - |y|) ∂(Pool.P0008.nu p m) := by ring
    _ ≤ (2 * sF n * 2 ^ n) * (1 - p / 16) ^ m := mul_le_mul_of_nonneg_left hpol this

end Pool.P0027

namespace Pool.P0027

theorem Phi_zero {n : ℕ} (c : Finset (Bits n ⊕ Bits n) → ℝ) : Phi c 0 = mlEval c 0 := by
  unfold Phi
  congr 1
  funext k
  rcases k with i | j
  · rfl
  · simp [biasF, fhat, trnc]

theorem walk_bound (hGF : gaussianFoolingProp) (hGT : gaussianTailProp) : ∃ K : ℝ, 0 < K ∧
    ∀ (n : ℕ) (c : Finset (Bits n ⊕ Bits n) → ℝ)
    (_ : ∀ w : (Bits n ⊕ Bits n) → Bool, mlEval c (fun i => sgnVal (w i)) = 1 ∨
      mlEval c (fun i => sgnVal (w i)) = -1) (t : ℝ) (_ : 1 ≤ t)
    (_ : ∀ ρ : Bits n ⊕ Bits n → Option Bool, fourierMass2 (fun z => mlEval c (restr ρ z)) ≤ t)
    (σ sthr δ : ℝ) (_ : 0 < σ) (_ : 0 < δ) (_ : δ < 1)
    (_ : 2 * σ ^ 2 * (sF n / 2 ^ n) ≤ δ) (_ : 4 * σ ^ 2 * (sF n / 2 ^ n) ^ 2 * 2 ^ n * sthr ≤ δ)
    (_ : 4 * (sF n / 2 ^ n) ^ 2 * 2 ^ n ≤ 1)
    (_ : σ ^ 2 ≤ 1 / (8 * Real.log (Fintype.card (Bits n ⊕ Bits n) / δ)))
    (_ : σ ^ 2 ≤ 1 / 100) (_ : 0 ≤ sthr) (_ : 0 < sF n) (m : ℕ),
    |forrExp (mlEval c) - unifExp (mlEval c)| ≤
      m * (K * δ * t + 4 * Fintype.card (Bits n ⊕ Bits n) * Real.exp (-1 / (2 * σ ^ 2)) +
        2 * (2 ^ n * (2 * Real.exp (-(2 ^ n / (2 * sF n)) ^ 2 / (2 * 2 ^ n))) +
          (2 ^ n * 2 ^ n) * (2 * Real.exp (-(2 ^ n * sthr) ^ 2 / (2 * 2 ^ n))))) +
      2 * sF n * 2 ^ n * (1 - σ ^ 2 / 16) ^ m := by
  obtain ⟨K, hK, H⟩ := step_bound hGF hGT
  refine ⟨K, hK, ?_⟩
  intro n c hBool t ht hL12 σ sthr δ hσ hδ0 hδ1 h1 h2 hv hV hp1 hs hsF m
  set T := 4 * (Fintype.card (Bits n ⊕ Bits n) : ℝ) * Real.exp (-1 / (2 * σ ^ 2))
  set E0 := K * δ * t + T
  set Bo := 2 ^ n * (2 * Real.exp (-(2 ^ n / (2 * sF n)) ^ 2 / (2 * (2:ℝ) ^ n)))
  set Bf := ((2:ℝ) ^ n * 2 ^ n) * (2 * Real.exp (-(2 ^ n * sthr) ^ 2 / (2 * (2:ℝ) ^ n)))
  have hE0 : 0 ≤ E0 := by positivity
  set p := (σ ^ 2).toNNReal with hpdef
  have hpr : (p : ℝ) = σ ^ 2 := Real.coe_toNNReal _ (sq_nonneg σ)
  have hp0 : 0 < p := by rw [← NNReal.coe_pos, hpr]; positivity
  have hp1' : (p : ℝ) ≤ 1 / 100 := by rw [hpr]; exact hp1
  have hstep : ∀ q : Bits n → ℝ, (∀ i, |q i| ≤ 1) → goodQ q → flatQ sthr q →
      |∫ g, Phi c (stepF σ q g) ∂(stdPi (Bits n)) - Phi c q| ≤ E0 :=
    fun q hq hg hf => H n c hBool t ht hL12 σ sthr δ hσ hδ0 hδ1 h1 h2 hv hV q hq hg hf
  have hk : ∀ k, |∫ q, Phi c q ∂(eta p n (k + 1)) - ∫ q, Phi c q ∂(eta p n k)| ≤
      E0 + 2 * (Bo + Bf) := by
    intro k
    refine (one_step c hBool σ sthr E0 hσ.le hE0 hstep k).trans ?_
    have := overflow_bound p k hsF (n := n)
    have := flat_bound p k hs (n := n)
    linarith
  have htel : ∀ m : ℕ, |∫ q, Phi c q ∂(eta p n m) - ∫ q, Phi c q ∂(eta p n 0)| ≤
      m * (E0 + 2 * (Bo + Bf)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      calc _ ≤ |∫ q, Phi c q ∂(eta p n (m + 1)) - ∫ q, Phi c q ∂(eta p n m)| +
            |∫ q, Phi c q ∂(eta p n m) - ∫ q, Phi c q ∂(eta p n 0)| := abs_sub_le _ _ _
        _ ≤ _ := by push_cast; linarith [hk m]
  have hend := endpoint hGT c hBool hp0 hp1' m (n := n)
  rw [hpr] at hend
  have h0 : ∫ q, Phi c q ∂(eta p n 0) = unifExp (mlEval c) := by
    rw [integral_eta_zero, Phi_zero, unifExp_eq]
  rw [← h0]
  calc _ ≤ |forrExp (mlEval c) - ∫ q, Phi c q ∂(eta p n m)| +
        |∫ q, Phi c q ∂(eta p n m) - ∫ q, Phi c q ∂(eta p n 0)| := abs_sub_le _ _ _
    _ ≤ _ := by linarith [htel m]

end Pool.P0027
end

-- ===== pool module Pool.P0027.Num =====
section

namespace Pool.P0027

theorem two_pow_le_exp (n : ℕ) : (2 : ℝ) ^ n ≤ Real.exp n := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc (2 : ℝ) ^ n ≤ (Real.exp 1) ^ n := pow_le_pow_left₀ (by norm_num) h2 n
    _ = Real.exp n := by rw [← Real.exp_nat_mul, mul_one]

theorem exp_neg_le (k : ℕ) (n : ℕ) (x : ℝ) (hx : (k : ℝ) * n ≤ x) :
    Real.exp (-x) ≤ 1 / ((2 : ℝ) ^ n) ^ k := by
  have h1 : ((2 : ℝ) ^ n) ^ k ≤ Real.exp x := by
    calc ((2 : ℝ) ^ n) ^ k ≤ (Real.exp n) ^ k := pow_le_pow_left₀ (by positivity) (two_pow_le_exp n) k
      _ = Real.exp (k * n) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp x := Real.exp_le_exp.mpr hx
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by positivity) h1

theorem pow_one_sub_le (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (m : ℕ) :
    (1 - x) ^ m ≤ Real.exp (-(x * m)) := by
  calc (1 - x) ^ m ≤ (Real.exp (-x)) ^ m :=
        pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg x) m
    _ = Real.exp (-(x * m)) := by rw [← Real.exp_nat_mul]; ring_nf

end Pool.P0027

namespace Pool.P0027

theorem num_hV (n N s e δ : ℝ) (hn : 1 ≤ n) (hN : 2 ≤ N) (hs1 : 1 ≤ s)
    (hlogN : Real.log N = n * Real.log 2) (hlogs : Real.log s = Real.log N / 2)
    (he0 : 0 < e) (he2 : e ^ 2 = 1 / (100 * n)) (hen : 1 / (10 * n) ≤ e)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hδge : 2 * e ^ 2 * e / s ≤ δ) :
    e ^ 2 ≤ 1 / (8 * Real.log (2 * N / δ)) := by
  have hs0 : 0 < s := by linarith
  have hn0 : 0 < n := by linarith
  have hq1 : 1 < 2 * N / δ := by rw [lt_div_iff₀ hδ0]; linarith
  have hLpos : 0 < Real.log (2 * N / δ) := Real.log_pos hq1
  have hεe : 1 / (1000 * n ^ 2) ≤ e ^ 2 * e := by
    rw [he2]
    calc 1 / (1000 * n ^ 2) = 1 / (100 * n) * (1 / (10 * n)) := by field_simp; ring
      _ ≤ 1 / (100 * n) * e := mul_le_mul_of_nonneg_left hen (by positivity)
  have hq2 : 2 * N / δ ≤ 1000 * n ^ 2 * N * s := by
    rw [div_le_iff₀ hδ0]
    have h1 : 1 ≤ 1000 * n ^ 2 * (e ^ 2 * e) := by
      have h' := mul_le_mul_of_nonneg_left hεe (by positivity : (0:ℝ) ≤ 1000 * n ^ 2)
      rwa [mul_one_div_cancel (by positivity)] at h'
    have h2 : 2 * N ≤ 1000 * n ^ 2 * N * s * (2 * e ^ 2 * e / s) := by
      have : 1000 * n ^ 2 * N * s * (2 * e ^ 2 * e / s) = 2 * N * (1000 * n ^ 2 * (e ^ 2 * e)) := by
        field_simp
      rw [this]; nlinarith
    calc 2 * N ≤ 1000 * n ^ 2 * N * s * (2 * e ^ 2 * e / s) := h2
      _ ≤ 1000 * n ^ 2 * N * s * δ := mul_le_mul_of_nonneg_left hδge (by positivity)
  have hL : Real.log (2 * N / δ) ≤ 8 * n := by
    have e1 : Real.log (1000 * n ^ 2 * N * s) =
        Real.log 1000 + 2 * Real.log n + Real.log N + Real.log s := by
      rw [Real.log_mul (by positivity) hs0.ne', Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_pow]; push_cast; ring
    have l2 := Real.log_two_lt_d9
    have l1000 : Real.log 1000 ≤ 10 * Real.log 2 := by
      have : (10 : ℝ) * Real.log 2 = Real.log ((2:ℝ) ^ 10) := by
        rw [Real.log_pow]; norm_num
      rw [this]
      exact Real.log_le_log (by norm_num) (by norm_num)
    have ln : Real.log n ≤ n - 1 := Real.log_le_sub_one_of_pos hn0
    calc Real.log (2 * N / δ) ≤ Real.log (1000 * n ^ 2 * N * s) :=
          Real.log_le_log (by positivity) hq2
      _ = _ := e1
      _ ≤ 8 * n := by rw [hlogs, hlogN]; nlinarith
  rw [he2, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

end Pool.P0027

namespace Pool.P0027

theorem pow_bound (n : ℕ) (N s : ℝ) (a b : ℕ) (hab : a + 3 ≤ b) (hN : 1 ≤ N) (hnN : (n : ℝ) ≤ N)
    (hsN : s ≤ N) (hs1 : 1 ≤ s) (C : ℝ) (hC : 0 ≤ C) :
    C * (n : ℝ) ^ 2 * N ^ a * (1 / N ^ b) ≤ C * n / s := by
  have hs0 : 0 < s := by linarith
  have hN0 : 0 < N := by linarith
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [mul_one_div, div_le_div_iff₀ (by positivity) hs0]
  have h1 : (n : ℝ) * N ^ a * s ≤ N ^ b := by
    calc (n : ℝ) * N ^ a * s ≤ N * N ^ a * N := by gcongr
      _ = N ^ (a + 2) := by ring
      _ ≤ N ^ b := pow_le_pow_right₀ hN (by omega)
  have : C * (n : ℝ) ^ 2 * N ^ a * s = C * n * ((n : ℝ) * N ^ a * s) := by ring
  rw [this]
  exact mul_le_mul_of_nonneg_left h1 (by positivity)

theorem num_final (n : ℕ) (hn : 1 ≤ n) (N s e rn sF K0 t' δ sthr : ℝ)
    (hN : N = 2 ^ n) (hs2 : s ^ 2 = N) (hs1 : 1 ≤ s) (he0 : 0 < e) (he1 : e ≤ 1 / 10)
    (he2 : e ^ 2 = 1 / (100 * n)) (hrn2 : rn ^ 2 = n) (hrn1 : 1 ≤ rn) (hsF : sF = e * s)
    (hsthr : sthr = 4 * rn / s) (hδ : δ = 2 * e ^ 2 * e / s + 16 * (e ^ 2) ^ 2 * rn / s)
    (hK0 : 0 < K0) (ht' : 1 ≤ t') :
    ((3200 * n ^ 2 : ℕ) : ℝ) * (K0 * δ * t' + 4 * (2 * N) * Real.exp (-1 / (2 * e ^ 2)) +
        2 * (N * (2 * Real.exp (-(N / (2 * sF)) ^ 2 / (2 * N))) +
          (N * N) * (2 * Real.exp (-(N * sthr) ^ 2 / (2 * N))))) +
      2 * sF * N * (1 - e ^ 2 / 16) ^ (3200 * n ^ 2) ≤
    (24 * K0 + 102404) * t' * (Real.log N / s) := by
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hN2 : (2 : ℝ) ≤ N := by
    rw [hN]; calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
  have hN0 : 0 < N := by linarith
  have hs0 : 0 < s := by linarith
  have hsN : s ≤ N := by nlinarith
  have hnN : (n : ℝ) ≤ N := by
    have := Nat.lt_two_pow_self (n := n)
    have : ((n : ℕ) : ℝ) < ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast this
    rw [hN]; push_cast at this; linarith
  have hrnn : rn ≤ n := by nlinarith
  have hen : e ^ 2 * (100 * n) = 1 := by rw [he2]; field_simp
  push_cast
  set A : ℝ := 3200 * (n : ℝ) ^ 2 with hA
  -- (i) the fooling term
  have P1 : A * δ ≤ 12 * n / s := by
    rw [hδ, ← add_div, mul_div_assoc', div_le_div_iff_of_pos_right hs0]
    have : A * (2 * e ^ 2 * e + 16 * (e ^ 2) ^ 2 * rn) = 64 * n * e * (e ^ 2 * (100 * n)) +
        5.12 * rn * (e ^ 2 * (100 * n)) ^ 2 := by rw [hA]; ring
    rw [this, hen]
    nlinarith
  -- exponentials
  have E1 : Real.exp (-1 / (2 * e ^ 2)) ≤ 1 / N ^ 50 := by
    rw [hN, neg_div]
    refine exp_neg_le 50 n _ ?_
    rw [le_div_iff₀ (by positivity)]
    push_cast
    have : (50:ℝ) * n * (2 * e ^ 2) = e ^ 2 * (100 * n) := by ring
    rw [this, hen]
  have E2 : Real.exp (-(N / (2 * sF)) ^ 2 / (2 * N)) ≤ 1 / N ^ 12 := by
    have : (N / (2 * sF)) ^ 2 / (2 * N) = 1 / (8 * e ^ 2) := by
      rw [hsF]; field_simp; rw [← hs2]; ring
    rw [neg_div, this, hN]
    refine exp_neg_le 12 n _ ?_
    rw [le_div_iff₀ (by positivity)]
    push_cast
    have : (12:ℝ) * n * (8 * e ^ 2) = 0.96 * (e ^ 2 * (100 * n)) := by ring
    rw [this, hen]; norm_num
  have E3 : Real.exp (-(N * sthr) ^ 2 / (2 * N)) ≤ 1 / N ^ 8 := by
    have : (N * sthr) ^ 2 / (2 * N) = 8 * n := by
      rw [hsthr]; field_simp; rw [← hs2, ← hrn2]; ring
    rw [neg_div, this, hN]
    exact exp_neg_le 8 n _ (by push_cast; linarith)
  have E4 : (1 - e ^ 2 / 16) ^ (3200 * n ^ 2) ≤ 1 / N ^ 2 := by
    refine (pow_one_sub_le (e ^ 2 / 16) (by positivity) (by nlinarith) _).trans ?_
    rw [hN]
    refine exp_neg_le 2 n _ ?_
    push_cast
    have : e ^ 2 / 16 * (3200 * (n : ℝ) ^ 2) = 2 * n * (e ^ 2 * (100 * n)) := by ring
    rw [this, hen]; linarith
  -- bounding each term by C * n / s
  have T2 : A * (4 * (2 * N) * Real.exp (-1 / (2 * e ^ 2))) ≤ 25600 * n / s := by
    calc A * (4 * (2 * N) * Real.exp (-1 / (2 * e ^ 2))) ≤ A * (4 * (2 * N) * (1 / N ^ 50)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left E1 (by positivity)) (by positivity)
      _ = 25600 * (n : ℝ) ^ 2 * N ^ 1 * (1 / N ^ 50) := by rw [hA]; ring
      _ ≤ 25600 * n / s := pow_bound n N s 1 50 (by norm_num) (by linarith) hnN hsN hs1 _ (by norm_num)
  have T3 : A * (2 * (N * (2 * Real.exp (-(N / (2 * sF)) ^ 2 / (2 * N))))) ≤ 12800 * n / s := by
    calc A * (2 * (N * (2 * Real.exp (-(N / (2 * sF)) ^ 2 / (2 * N))))) ≤
          A * (2 * (N * (2 * (1 / N ^ 12)))) := by gcongr
      _ = 12800 * (n : ℝ) ^ 2 * N ^ 1 * (1 / N ^ 12) := by rw [hA]; ring
      _ ≤ 12800 * n / s := pow_bound n N s 1 12 (by norm_num) (by linarith) hnN hsN hs1 _ (by norm_num)
  have T4 : A * (2 * ((N * N) * (2 * Real.exp (-(N * sthr) ^ 2 / (2 * N))))) ≤ 12800 * n / s := by
    calc A * (2 * ((N * N) * (2 * Real.exp (-(N * sthr) ^ 2 / (2 * N))))) ≤
          A * (2 * ((N * N) * (2 * (1 / N ^ 8)))) := by gcongr
      _ = 12800 * (n : ℝ) ^ 2 * N ^ 2 * (1 / N ^ 8) := by rw [hA]; ring
      _ ≤ 12800 * n / s := pow_bound n N s 2 8 (by norm_num) (by linarith) hnN hsN hs1 _ (by norm_num)
  have T5 : 2 * sF * N * (1 - e ^ 2 / 16) ^ (3200 * n ^ 2) ≤ 2 * n / s := by
    calc 2 * sF * N * (1 - e ^ 2 / 16) ^ (3200 * n ^ 2) ≤ 2 * sF * N * (1 / N ^ 2) :=
          mul_le_mul_of_nonneg_left E4 (by rw [hsF]; positivity)
      _ = 2 * e / s := by
          rw [hsF, ← hs2]
          have : s ≠ 0 := hs0.ne'
          field_simp
      _ ≤ 2 * n / s := by
          apply div_le_div_of_nonneg_right _ hs0.le; nlinarith
  have hlog : (n : ℝ) ≤ 2 * Real.log N := by
    rw [hN, Real.log_pow]
    have h2 : (1:ℝ) / 2 ≤ Real.log 2 := by
      have := Real.log_two_gt_d9; norm_num at this ⊢; linarith
    have := mul_le_mul_of_nonneg_left h2 hn0.le
    linarith
  have hsum : A * (K0 * δ * t' + 4 * (2 * N) * Real.exp (-1 / (2 * e ^ 2)) +
        2 * (N * (2 * Real.exp (-(N / (2 * sF)) ^ 2 / (2 * N))) +
          (N * N) * (2 * Real.exp (-(N * sthr) ^ 2 / (2 * N))))) +
      2 * sF * N * (1 - e ^ 2 / 16) ^ (3200 * n ^ 2) ≤ (12 * K0 * t' + 51202) * (n / s) := by
    have hKt : A * (K0 * δ * t') ≤ 12 * K0 * t' * (n / s) := by
      have : A * (K0 * δ * t') = K0 * t' * (A * δ) := by ring
      rw [this]
      calc K0 * t' * (A * δ) ≤ K0 * t' * (12 * n / s) :=
            mul_le_mul_of_nonneg_left P1 (by positivity)
        _ = 12 * K0 * t' * (n / s) := by ring
    have e3 : A * (2 * (N * (2 * Real.exp (-(N / (2 * sF)) ^ 2 / (2 * N))) +
          (N * N) * (2 * Real.exp (-(N * sthr) ^ 2 / (2 * N))))) =
        A * (2 * (N * (2 * Real.exp (-(N / (2 * sF)) ^ 2 / (2 * N))))) +
        A * (2 * ((N * N) * (2 * Real.exp (-(N * sthr) ^ 2 / (2 * N))))) := by ring
    have : (12 * K0 * t' + 51202) * (n / s) = 12 * K0 * t' * (n / s) + 25600 * n / s +
        12800 * n / s + 12800 * n / s + 2 * n / s := by ring
    rw [this, mul_add, mul_add, e3]
    linarith
  calc _ ≤ (12 * K0 * t' + 51202) * (n / s) := hsum
    _ ≤ (12 * K0 * t' + 51202 * t') * (n / s) := by
        gcongr; linarith
    _ = (12 * K0 + 51202) * t' * (n / s) := by ring
    _ ≤ (12 * K0 + 51202) * t' * (2 * Real.log N / s) := by gcongr
    _ = (24 * K0 + 102404) * t' * (Real.log N / s) := by ring

end Pool.P0027
end

-- ===== pool module Pool.P0027.Main =====
section

open MeasureTheory ProbabilityTheory ForrWalk Pool.P0002
 
open scoped NNReal Matrix

namespace Pool.P0027

theorem main (hGF : gaussianFoolingProp) (hGT : gaussianTailProp) :
    ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ) (hn : 1 ≤ n) (c : Finset (Bits n ⊕ Bits n) → ℝ)
      (hBool : ∀ z : (Bits n ⊕ Bits n) → Bool,
        mlEval c (fun i => sgnVal (z i)) = 1 ∨ mlEval c (fun i => sgnVal (z i)) = -1)
      (t : ℝ) (ht : 0 ≤ t)
      (hL12 : ∀ ρ : Bits n ⊕ Bits n → Option Bool,
        fourierMass2 (fun z => mlEval c (restr ρ z)) ≤ t),
      |forrExp (mlEval c) - unifExp (mlEval c)| ≤
        K * max t 1 * (Real.log ((2 : ℝ) ^ n) / Real.sqrt ((2 : ℝ) ^ n)) := by
  obtain ⟨K0, hK0, W⟩ := walk_bound hGF hGT
  refine ⟨24 * K0 + 102404, by positivity, ?_⟩
  intro n hn c hBool t ht hL12
  set t' := max t 1 with ht'def
  have ht' : 1 ≤ t' := le_max_right _ _
  have hL12' : ∀ ρ : Bits n ⊕ Bits n → Option Bool,
      fourierMass2 (fun z => mlEval c (restr ρ z)) ≤ t' := fun ρ => (hL12 ρ).trans (le_max_left _ _)
  -- basic quantities
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set N : ℝ := (2 : ℝ) ^ n with hNdef
  have hN2 : (2 : ℝ) ≤ N := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
  have hnN : (n : ℝ) ≤ N := by
    have := Nat.lt_two_pow_self (n := n)
    have : ((n : ℕ) : ℝ) < ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at this; linarith
  set s : ℝ := Real.sqrt N with hsdef
  have hs2 : s ^ 2 = N := Real.sq_sqrt (by linarith)
  have hs1 : 1 ≤ s := by rw [hsdef]; exact Real.one_le_sqrt.mpr (by linarith)
  have hsN : s ≤ N := by nlinarith
  set ε : ℝ := epsF n with hεdef
  have hε : ε = 1 / (100 * n) := rfl
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hε1 : ε ≤ 1 / 100 := by
    rw [hε]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hεn : ε * (100 * n) = 1 := by rw [hε]; field_simp
  set e : ℝ := Real.sqrt ε with hedef
  have he2 : e ^ 2 = ε := Real.sq_sqrt hε0.le
  have he0 : 0 < e := Real.sqrt_pos.mpr hε0
  have he1 : e ≤ 1 / 10 := by nlinarith
  have hen : 1 / (10 * n) ≤ e := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hsF : sF n = e * s := by
    unfold sF; rw [hedef, hsdef, ← Real.sqrt_mul hε0.le]
  set rn : ℝ := Real.sqrt n with hrndef
  have hrn2 : rn ^ 2 = n := Real.sq_sqrt (by linarith)
  have hrn1 : 1 ≤ rn := by rw [hrndef]; exact Real.one_le_sqrt.mpr hnr
  have hrnn : rn ≤ n := by nlinarith
  -- parameters
  obtain ⟨sthr, hsthr⟩ : ∃ x : ℝ, x = 4 * rn / s := ⟨_, rfl⟩
  obtain ⟨δ, hδdef⟩ : ∃ x : ℝ,
      x = 2 * e ^ 2 * (sF n / 2 ^ n) + 4 * e ^ 2 * (sF n / 2 ^ n) ^ 2 * 2 ^ n * sthr := ⟨_, rfl⟩
  have hsFN : sF n / 2 ^ n = e / s := by
    rw [hsF, ← hNdef, ← hs2]; field_simp
  have hδ : δ = 2 * ε * e / s + 16 * ε ^ 2 * rn / s := by
    rw [hδdef, hsFN, ← hNdef, ← hs2, ← he2, hsthr]
    field_simp
    ring
  have hδpos1 : 0 < 2 * ε * e / s := by positivity
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδ1 : δ < 1 := by
    rw [hδ]
    have a1 : 2 * ε * e / s ≤ 2 * ε * e := div_le_self (by positivity) hs1
    have a2 : 16 * ε ^ 2 * rn / s ≤ 16 * ε ^ 2 * rn := div_le_self (by positivity) hs1
    have a3 : ε * rn ≤ 1 / 100 := by
      have : ε * rn ≤ ε * n := mul_le_mul_of_nonneg_left hrnn hε0.le
      nlinarith
    nlinarith
  have h1 : 2 * e ^ 2 * (sF n / 2 ^ n) ≤ δ := by
    rw [hδdef]; have : 0 ≤ 4 * e ^ 2 * (sF n / 2 ^ n) ^ 2 * 2 ^ n * sthr := by
      rw [hsthr]; positivity
    linarith
  have h2 : 4 * e ^ 2 * (sF n / 2 ^ n) ^ 2 * 2 ^ n * sthr ≤ δ := by
    rw [hδdef]; have : 0 ≤ 2 * e ^ 2 * (sF n / 2 ^ n) := by rw [hsFN]; positivity
    linarith
  have hv : 4 * (sF n / 2 ^ n) ^ 2 * 2 ^ n ≤ 1 := by
    rw [hsFN, ← hNdef, ← hs2]
    have : 4 * (e / s) ^ 2 * s ^ 2 = 4 * e ^ 2 := by field_simp
    rw [this, he2]; linarith
  have hcard : ((Fintype.card (Bits n ⊕ Bits n) : ℕ) : ℝ) = 2 * N := by
    simp [hNdef]; ring
  have hV : e ^ 2 ≤ 1 / (8 * Real.log (Fintype.card (Bits n ⊕ Bits n) / δ)) := by
    rw [hcard]
    refine num_hV n N s e δ hnr hN2 hs1 (by rw [hNdef, Real.log_pow])
      (by rw [hsdef, Real.log_sqrt (by linarith)]) he0 (by rw [he2, hε]) hen hδ0 hδ1 ?_
    rw [hδ, he2]; have : 0 ≤ 16 * ε ^ 2 * rn / s := by positivity
    linarith
  have hp1 : e ^ 2 ≤ 1 / 100 := by rw [he2]; exact hε1
  have hsthr0 : 0 ≤ sthr := by rw [hsthr]; positivity
  have hsF0 : 0 < sF n := by rw [hsF]; have : 0 < s := by linarith
                             positivity
  have key := W n c hBool t' ht' hL12' e sthr δ he0 hδ0 hδ1 h1 h2 hv hV hp1 hsthr0 hsF0 (3200 * n ^ 2)
  rw [hcard] at key
  refine key.trans ?_
  have := num_final n hn N s e rn (sF n) K0 t' δ sthr hNdef hs2 hs1 he0 he1 (by rw [he2, hε])
    hrn2 hrn1 hsF hsthr (by rw [hδ, he2]) hK0 ht'
  exact this

end Pool.P0027
end

-- ===== pool module Pool.P0027.Statement =====
section

/-! The main result: `Pool.Task.Main` (the official slot `forrelation_pseudorandom`). -/

namespace Pool.P0027

 theorem forrelation_pseudorandom : Pool.Task.Main := fun hGF hGT => main hGF hGT

end Pool.P0027
end

namespace ForrWalk
-- but the fixed part above and the main-theorem statement must not be
-- modified.

/-- The main theorem: the discrete Forrelation distribution `F_n` fools
every Boolean `C` whose ±1-restrictions have level-2 Fourier mass at most
`t`, up to `O(max(t,1)·log N/√N)` (existential-constant form). -/
theorem forrelation_pseudorandom (hGF : gaussianFoolingProp) (hGT : gaussianTailProp) :
    ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ) (hn : 1 ≤ n) (c : Finset (Bits n ⊕ Bits n) → ℝ)
      (hBool : ∀ z : (Bits n ⊕ Bits n) → Bool,
        mlEval c (fun i => sgnVal (z i)) = 1 ∨ mlEval c (fun i => sgnVal (z i)) = -1)
      (t : ℝ) (ht : 0 ≤ t)
      (hL12 : ∀ ρ : Bits n ⊕ Bits n → Option Bool,
        fourierMass2 (fun z => mlEval c (restr ρ z)) ≤ t),
      |forrExp (mlEval c) - unifExp (mlEval c)| ≤
        K * max t 1 * (Real.log ((2 : ℝ) ^ n) / Real.sqrt ((2 : ℝ) ^ n)) :=
  -- CHECKPOINT forrelation_pseudorandom BEGIN
  by
    first | exact Pool.P0027.forrelation_pseudorandom | (apply Pool.P0027.forrelation_pseudorandom <;> assumption)
  -- CHECKPOINT forrelation_pseudorandom END

end ForrWalk
