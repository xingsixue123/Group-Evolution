import Pool.P0052.PoolProcess

/-!
# Cover locality: merges read the cover data only between breakpoints (P0045 C7, part a)

P0030's chain cover `Covered E C t θ F j len` evaluates `Lint C f e₁ e₂ = C f e₂ − C f e₁` only for
members `f` of `F` or `f = j`, with `E f ≤ e₁`, and with `e₁, e₂` among the entry epochs of `F ∪ {j}` and `t`.
A machine that runs P0052's process therefore needs to store only these interval losses, not the whole
loss history.

* `AgreeOn E C C' Q S`: `C` and `C'` give each copy of `Q` the same interval losses between points of `S`,
  from its entry on. `bp E t Q`: the breakpoints of `Q` (entry epochs of its copies, and `t`).
* `pieceSum_congr`, `covered_congr`: chain sums and covers agree.
* `filterRound_congr`, `mstep_congr`, `iter_congr`: one Filter round, one merge iteration (P0042 `mstep`) and
  `K` iterations from a pool `Q` agree whenever `C, C'` agree on `Q`'s breakpoints.
* `pools_congr`: P0052's sub-pool process is unchanged when the cover data are changed by a per-copy
  shift from the copy's entry on (for example true cumulative losses versus losses since entry).
-/

open Finset

namespace Pool.P0068

open Pool.P0030 Pool.P0034 Pool.P0042

variable {ι : Type*} [LinearOrder ι] (E : ι → ℕ) (t : ℕ) (θ : ℝ)

/-- `C` and `C'` give the same interval losses to every copy of `Q` between points of `S` that are
not before the copy's entry. -/
def AgreeOn (C C' : ι → ℕ → ℝ) (Q : Finset ι) (S : Set ℕ) : Prop :=
  ∀ f ∈ Q, ∀ e₁ ∈ S, ∀ e₂ ∈ S, E f ≤ e₁ → Lint C f e₁ e₂ = Lint C' f e₁ e₂

/-- The breakpoints of a pool: entry epochs of its copies, and the current epoch `t`. -/
def bp (Q : Finset ι) : Set ℕ := {e | e = t ∨ ∃ g ∈ Q, E g = e}

variable {E t}

theorem AgreeOn.mono {C C' : ι → ℕ → ℝ} {Q Q' : Finset ι} {S : Set ℕ} (h : AgreeOn E C C' Q S)
    (hQ : Q' ⊆ Q) : AgreeOn E C C' Q' S := fun f hf => h f (hQ hf)

theorem AgreeOn.mono_set {C C' : ι → ℕ → ℝ} {Q : Finset ι} {S S' : Set ℕ} (h : AgreeOn E C C' Q S)
    (hS : S' ⊆ S) : AgreeOn E C C' Q S' :=
  fun f hf e₁ he₁ e₂ he₂ hle => h f hf e₁ (hS he₁) e₂ (hS he₂) hle

theorem bp_mono {Q Q' : Finset ι} (hQ : Q' ⊆ Q) : bp E t Q' ⊆ bp E t Q := by
  rintro e (h | ⟨g, hg, rfl⟩)
  · exact Or.inl h
  · exact Or.inr ⟨g, hQ hg, rfl⟩

theorem pieceSum_congr {C C' : ι → ℕ → ℝ} {F : Finset ι} {S : Set ℕ}
    (hS : ∀ g ∈ F, E g ∈ S) (htS : t ∈ S) (h : AgreeOn E C C' F S) :
    ∀ (ch : List ι) (a : ℕ), ChainOK E t ch a → a ∈ S → (∀ f ∈ ch, f ∈ F) →
      pieceSum E C t ch a = pieceSum E C' t ch a
  | [], _, hok, _, _ => by simp [pieceSum]
  | [f], a, hok, ha, hF => by
    simp only [pieceSum]
    exact h f (hF f (by simp)) a ha t htS hok.1
  | f :: g :: rest, a, hok, ha, hF => by
    simp only [pieceSum]
    have hg : g ∈ F := hF g (by simp)
    rw [h f (hF f (by simp)) a ha (E g) (hS g hg) hok.1,
      pieceSum_congr hS htS h (g :: rest) (E g) hok.2.2 (hS g hg) (fun x hx => hF x (by simp [hx]))]

/-- Covers read the cover data only between breakpoints. -/
theorem covered_congr {C C' : ι → ℕ → ℝ} {F : Finset ι} {j : ι} {len : ℕ} {S : Set ℕ}
    (hS : ∀ g ∈ F, E g ∈ S) (hjS : E j ∈ S) (htS : t ∈ S) (h : AgreeOn E C C' F S)
    (hj : Lint C j (E j) t = Lint C' j (E j) t) :
    Covered E C t θ F j len ↔ Covered E C' t θ F j len := by
  unfold Covered
  constructor
  · rintro ⟨ch, hlen, hF, hok, hle⟩
    refine ⟨ch, hlen, hF, hok, ?_⟩
    rw [← pieceSum_congr hS htS h ch (E j) hok hjS hF, ← hj]
    exact hle
  · rintro ⟨ch, hlen, hF, hok, hle⟩
    refine ⟨ch, hlen, hF, hok, ?_⟩
    rw [pieceSum_congr hS htS h ch (E j) hok hjS hF, hj]
    exact hle

/-- One Filter round reads the cover data only between the pool's breakpoints. -/
theorem filterRound_congr {C C' : ι → ℕ → ℝ} {Q F : Finset ι} {len : ℕ}
    (hF : F ⊆ Q) (h : AgreeOn E C C' Q (bp E t Q)) :
    filterRound E C t θ Q F len = filterRound E C' t θ Q F len := by
  classical
  unfold filterRound
  congr 1
  refine Finset.filter_congr fun j hj => ?_
  rw [covered_congr θ (S := bp E t Q) (fun g hg => Or.inr ⟨g, hF hg, rfl⟩) (Or.inr ⟨j, hj, rfl⟩)
    (Or.inl rfl) (h.mono hF) (h j hj (E j) (Or.inr ⟨j, hj, rfl⟩) t (Or.inl rfl) le_rfl)]

variable [Fintype ι]

theorem mstep_congr {C C' : ι → ℕ → ℝ} (L : ℕ) {Q : Finset ι} (y : ι → Bool)
    (h : AgreeOn E C C' Q (bp E t Q)) : mstep E C t θ L Q y = mstep E C' t θ L Q y := by
  unfold mstep
  exact filterRound_congr θ (Finset.filter_subset _ _) h

/-- `K` merge iterations from the pool `Q` read the cover data only between `Q`'s breakpoints. -/
theorem iter_congr {C C' : ι → ℕ → ℝ} (L : ℕ) (Q : Finset ι) (h : AgreeOn E C C' Q (bp E t Q)) :
    ∀ (K : ℕ) (φ : Fin K → ι → Bool),
      iter (mstep E C t θ L) Q K φ = iter (mstep E C' t θ L) Q K φ
  | 0, _ => rfl
  | K + 1, φ => by
    simp only [iter]
    rw [iter_congr L Q h K (Fin.init φ)]
    have hsub : iter (mstep E C' t θ L) Q K (Fin.init φ) ⊆ Q :=
      iter_sub (mstep E C' t θ L) Q (fun Q' y => mstep_sub E C' t θ L Q' y) K _
    exact mstep_congr θ L _ ((h.mono hsub).mono_set (bp_mono hsub))

/-- If `C` and `C'` give every copy the same interval losses from its entry on (for example true cumulative losses
and losses since entry), then P0052's sub-pool process is the same for both. -/
theorem pools_congr {C C' : ι → ℕ → ℝ} (h : ∀ c e₁ e₂, E c ≤ e₁ → Lint C c e₁ e₂ = Lint C' c e₁ e₂)
    (R K : ℕ) (lev : ℕ → ℕ) (ωs : ι → Bool) (φ : ℕ → ℕ → Fin K → ι → Bool) :
    ∀ a, Pool.P0052.pools E C θ R K lev ωs φ a = Pool.P0052.pools E C' θ R K lev ωs φ a := by
  have hall : ∀ (t' : ℕ) (Q : Finset ι), AgreeOn E C C' Q (bp E t' Q) :=
    fun _ _ f _ e₁ _ e₂ _ hle => h f e₁ e₂ hle
  have hone : ∀ a ℓ P, Pool.P0052.mergeOne E C θ R K φ a ℓ P = Pool.P0052.mergeOne E C' θ R K φ a ℓ P := by
    intro a ℓ P
    unfold Pool.P0052.mergeOne
    rw [iter_congr θ R _ (hall (a + 1) _)]
  have hupto : ∀ a m P, Pool.P0052.mergeUpTo E C θ R K φ a m P = Pool.P0052.mergeUpTo E C' θ R K φ a m P := by
    intro a m
    induction m with
    | zero => intro P; exact hone a 0 P
    | succ m ih => intro P; simp only [Pool.P0052.mergeUpTo]; rw [ih, hone]
  intro a
  induction a with
  | zero => rfl
  | succ a ih => simp only [Pool.P0052.pools]; rw [ih, hupto]

end Pool.P0068
