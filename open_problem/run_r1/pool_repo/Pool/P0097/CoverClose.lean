import Pool.Prelude
import Pool.P0068.Locality

/-!
# Cover sandwich: covers under close cover data

If two cover data are `w`-close (`Close`: every interval loss of the relevant copies inside `[lo, hi]`, from
entry on, differs by at most `w`), then a P0030 chain cover under one, with margin `θ`, is a chain cover under the
other with margin `θ + (len + 1)·w` (`covered_of_close`). With P0097's concentration this turns estimated covers into covers under `Ctrue` (true losses over slot-occupied epochs).
-/

open Finset Pool.P0030

namespace Pool.P0097

variable {ι : Type*} [LinearOrder ι] (E : ι → ℕ) (t : ℕ)

/-- Two cover data are `w`-close for a set of copies `F` on the intervals `[e₁, e₂] ⊆ [lo, hi]` that start at or
after the copy's entry. -/
def Close (C C' : ι → ℕ → ℝ) (F : Finset ι) (w : ℝ) (lo hi : ℕ) : Prop :=
  ∀ f ∈ F, ∀ e₁ e₂, E f ≤ e₁ → lo ≤ e₁ → e₁ ≤ e₂ → e₂ ≤ hi → |Lint C f e₁ e₂ - Lint C' f e₁ e₂| ≤ w

theorem pieceSum_close {C C' : ι → ℕ → ℝ} {F : Finset ι} {w : ℝ} {lo A : ℕ} (h : Close E C C' F w lo A)
    (htA : t ≤ A) :
    ∀ (ch : List ι) (a : ℕ), lo ≤ a → ChainOK E t ch a → (∀ f ∈ ch, f ∈ F) →
      |pieceSum E C t ch a - pieceSum E C' t ch a| ≤ ch.length * w
  | [], _, _, hok, _ => hok.elim
  | [f], a, hlo, hok, hF => by
    simp only [pieceSum, List.length_singleton, Nat.cast_one, one_mul]
    exact h f (hF f (by simp)) a t hok.1 hlo hok.2 htA
  | f :: g :: rest, a, hlo, hok, hF => by
    simp only [pieceSum]
    have h1 := h f (hF f (by simp)) a (E g) hok.1 hlo hok.2.1
      ((Pool.P0068.chainOK_le (E := E) (t := t) (g :: rest) (E g) hok.2.2).trans htA)
    have h2 := pieceSum_close h htA (g :: rest) (E g) (hlo.trans hok.2.1) hok.2.2
      (fun x hx => hF x (by simp [hx]))
    simp only [List.length_cons] at h2 ⊢
    push_cast at h2 ⊢
    calc |Lint C f a (E g) + pieceSum E C t (g :: rest) (E g) -
          (Lint C' f a (E g) + pieceSum E C' t (g :: rest) (E g))|
        = |(Lint C f a (E g) - Lint C' f a (E g)) +
            (pieceSum E C t (g :: rest) (E g) - pieceSum E C' t (g :: rest) (E g))| := by ring_nf
      _ ≤ |Lint C f a (E g) - Lint C' f a (E g)| +
            |pieceSum E C t (g :: rest) (E g) - pieceSum E C' t (g :: rest) (E g)| := abs_add_le _ _
      _ ≤ w + (rest.length + 1) * w := add_le_add h1 h2
      _ = (rest.length + 1 + 1) * w := by ring

/-- **Cover sandwich.** If the cover data `C` and `C'` are `w`-close on the filter copies and on `j`, on intervals inside
`j`'s lifespan `[E j, t]`, then a chain cover of `j` under `C` with margin `θ` is a chain cover under `C'` with margin
`θ + (len + 1)·w`. -/
theorem covered_of_close {C C' : ι → ℕ → ℝ} {F : Finset ι} {w θ : ℝ} {j : ι} {len : ℕ}
    (hw : 0 ≤ w) (hF : Close E C C' F w (E j) t) (hj : Close E C C' {j} w (E j) t)
    (hc : Covered E C t θ F j len) : Covered E C' t (θ + (len + 1) * w) F j len := by
  obtain ⟨ch, hlen, hchF, hok, hle⟩ := hc
  refine ⟨ch, hlen, hchF, hok, ?_⟩
  have hp := pieceSum_close E t hF le_rfl ch (E j) le_rfl hok hchF
  have hjt : E j ≤ t := Pool.P0068.chainOK_le ch (E j) hok
  have hjj := hj j (Finset.mem_singleton_self j) (E j) t le_rfl le_rfl hjt le_rfl
  have hlen' : (ch.length : ℝ) ≤ len := by exact_mod_cast hlen
  have h1 := (abs_le.1 hp).1
  have h2 := (abs_le.1 hjj).2
  have h3 : (ch.length : ℝ) * w ≤ len * w := mul_le_mul_of_nonneg_right hlen' hw
  nlinarith

end Pool.P0097
