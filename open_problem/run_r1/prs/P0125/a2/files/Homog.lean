import Pool.P0065.Threads

/-!
# Scaling invariance of covers and pool processes

The cover test of P0030 compares a chain's loss with the covered copy's loss, up to a margin `θ`. It is linear
in the cover data. So scaling the data and the margin by the same factor `σ > 0` changes no cover, no merge
and no pool:

* `sc σ C`: the data `σ·C`; `Lint_sc`, `pieceSum_sc`.
* **`covered_sc`**: `Covered E (σ·C) t (σθ) F j len ↔ Covered E C t θ F j len`.
* `filterRound_sc`, `mstep_sc`, `iter_sc`, `mergeOne_sc`, `mergeUpTo_sc`.
* **`tpools_sc`**: P0065's threaded pools are the same for `(σ·C, σθ)` and `(C, θ)`.

Use: importance-weighted estimates `s·(observed bits)` (P0095's `Chat`) give the same process as the raw observed
bits with margin `θ/s`. This is the form in which a machine that stores bit counts (P0104) runs the
one-free-observation process.
-/

namespace Pool.P0125

open Finset Pool.P0030 Pool.P0034 Pool.P0042 Pool.P0052 Pool.P0065

section Cover

variable {ι : Type*} (E : ι → ℕ) (t : ℕ) (C : ι → ℕ → ℝ) {σ : ℝ}

/-- Scaled cover data. -/
def sc (σ : ℝ) (C : ι → ℕ → ℝ) : ι → ℕ → ℝ := fun x u => σ * C x u

theorem Lint_sc (i : ι) (a b : ℕ) : Lint (sc σ C) i a b = σ * Lint C i a b := by
  unfold Lint sc; ring

theorem pieceSum_sc : ∀ (ch : List ι) (a : ℕ), pieceSum E (sc σ C) t ch a = σ * pieceSum E C t ch a
  | [], _ => by simp [pieceSum]
  | [f], a => by simp only [pieceSum]; exact Lint_sc C f a t
  | f :: g :: rest, a => by
    simp only [pieceSum]
    rw [pieceSum_sc (g :: rest) (E g), Lint_sc]
    ring

/-- **Covers are invariant under scaling the data and the margin by the same positive factor.** -/
theorem covered_sc (hσ : 0 < σ) (θ : ℝ) (F : Finset ι) (j : ι) (len : ℕ) :
    Covered E (sc σ C) t (σ * θ) F j len ↔ Covered E C t θ F j len := by
  unfold Covered
  simp only [pieceSum_sc, Lint_sc]
  constructor
  · rintro ⟨ch, h1, h2, h3, h4⟩
    refine ⟨ch, h1, h2, h3, ?_⟩
    have : σ * (pieceSum E C t ch (E j) - θ) ≤ σ * Lint C j (E j) t := by linarith
    exact le_of_mul_le_mul_left this hσ
  · rintro ⟨ch, h1, h2, h3, h4⟩
    refine ⟨ch, h1, h2, h3, ?_⟩
    nlinarith

end Cover

section Merge

variable {ι : Type*} [LinearOrder ι] [Fintype ι] (E : ι → ℕ) (C : ι → ℕ → ℝ) {σ : ℝ} (hσ : 0 < σ)
  (θ : ℝ) (R K : ℕ)
include hσ

theorem filterRound_sc (t : ℕ) (Q F : Finset ι) (len : ℕ) :
    filterRound E (sc σ C) t (σ * θ) Q F len = filterRound E C t θ Q F len := by
  classical
  unfold filterRound
  congr 1
  exact Finset.filter_congr fun x _ => not_congr (covered_sc E t C hσ θ F x len)

theorem mstep_sc (t : ℕ) (Q : Finset ι) (y : ι → Bool) :
    mstep E (sc σ C) t (σ * θ) R Q y = mstep E C t θ R Q y := by
  unfold mstep
  exact filterRound_sc E C hσ θ t Q _ R

theorem iter_sc (t : ℕ) (Q : Finset ι) : ∀ (K : ℕ) (φ : Fin K → ι → Bool),
    iter (mstep E (sc σ C) t (σ * θ) R) Q K φ = iter (mstep E C t θ R) Q K φ := by
  intro K
  induction K with
  | zero => intro φ; rfl
  | succ K ih =>
    intro φ
    simp only [iter]
    rw [ih, mstep_sc E C hσ θ R]

theorem mergeOne_sc (φ : ℕ → ℕ → Fin K → ι → Bool) (a ℓ : ℕ) (P : ℕ → Finset ι) :
    mergeOne E (sc σ C) (σ * θ) R K φ a ℓ P = mergeOne E C θ R K φ a ℓ P := by
  unfold mergeOne
  rw [iter_sc E C hσ θ R]

theorem mergeUpTo_sc (φ : ℕ → ℕ → Fin K → ι → Bool) (a : ℕ) : ∀ m (P : ℕ → Finset ι),
    mergeUpTo E (sc σ C) (σ * θ) R K φ a m P = mergeUpTo E C θ R K φ a m P := by
  intro m
  induction m with
  | zero => intro P; exact mergeOne_sc E C hσ θ R K φ a 0 P
  | succ m ih => intro P; simp only [mergeUpTo]; rw [ih, mergeOne_sc E C hσ θ R K]

/-- **P0065's threaded pools are invariant under scaling the cover data and the margin together.** -/
theorem tpools_sc (thr0 : ι → ℕ) (D Lv : ℕ) (Bt : ℕ → ℕ) (lev : ℕ → ℕ → ℕ) (ωs : ι → Bool)
    (φ : ℕ → ℕ → ℕ → Fin K → ι → Bool) : ∀ a,
    tpools E thr0 (sc σ C) (σ * θ) R K D Lv Bt lev ωs φ a = tpools E thr0 C θ R K D Lv Bt lev ωs φ a := by
  intro a
  induction a with
  | zero => rfl
  | succ a ih =>
    funext r
    simp only [tpools]
    rw [ih]
    split_ifs
    · rw [mergeUpTo_sc E C hσ θ R K]
    · rfl

end Merge

end Pool.P0125
