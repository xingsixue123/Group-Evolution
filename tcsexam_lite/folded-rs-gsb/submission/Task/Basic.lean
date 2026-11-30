/-
Self-contained statement layer for a theorem in coding theory: explicit
folded Reed–Solomon codes achieve list-decoding capacity with optimal
list size.

The fixed part (everything above the end-of-fixed-part marker line) is
the definition layer the main theorem's statement needs: relative
Hamming distance, list-decodability, generators of `Fˣ`, appropriate
evaluation points, folded evaluation blocks, and the folded
Reed–Solomon code as a submodule of words. Fidelity notes live in
`tests/reference/`.
-/

import Mathlib

namespace FoldedRSGSB

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-! ## Words, distance, and list-decodability -/

/-- Relative (fractional) Hamming distance between two words over the
block alphabet `Fˢ`, as a rational number. -/
def relDist {n s : ℕ} (x y : Fin n → Fin s → F) : ℚ :=
  ((Finset.univ.filter fun i => x i ≠ y i).card : ℚ) / n

open Classical in
/-- List-decodability with radius `ρ` and list size `L`: every radius-`ρ`
Hamming ball contains at most `L` codewords. -/
noncomputable def ListDecodable {n s : ℕ} (C : Submodule F (Fin n → Fin s → F))
    (ρ : ℚ) (L : ℚ) : Prop :=
  ∀ y : Fin n → Fin s → F,
    ((Finset.univ.filter fun c : Fin n → Fin s → F =>
        c ∈ C ∧ relDist y c ≤ ρ).card : ℚ) ≤ L

/-! ## The field, its generator, and appropriate evaluation points -/

/-- `γ` generates the multiplicative group `Fˣ`. -/
def IsGenerator (γ : F) : Prop := ∀ x : F, x ≠ 0 → ∃ i : ℕ, γ ^ i = x

/-- Appropriate evaluation points: the `s·n` shifted points
`γ^j · αᵢ` (`j ∈ {0, …, s−1}`, `i ∈ {1, …, n}`) are pairwise distinct. -/
def Appropriate (γ : F) (s : ℕ) {n : ℕ} (α : Fin n → F) : Prop :=
  Function.Injective fun ij : Fin s × Fin n => γ ^ (ij.1 : ℕ) * α ij.2

/-! ## Folded Reed–Solomon codes -/

/-- The folded evaluation block of `f` at `a`: the `s` values
`f(a), f(γ·a), …, f(γ^{s−1}·a)`. -/
def foldEval (γ : F) (s : ℕ) (f : Polynomial F) (a : F) : Fin s → F :=
  fun j => f.eval (γ ^ (j : ℕ) * a)

/-- The folded Reed–Solomon encoding linear map: a message polynomial is
sent to the word of its folded evaluation blocks at `α₁, …, αₙ`. -/
def frsEncodeLM (γ : F) (s : ℕ) {n : ℕ} (α : Fin n → F) :
    Polynomial F →ₗ[F] (Fin n → Fin s → F) where
  toFun f := fun i => foldEval γ s f (α i)
  map_add' f g := by
    funext i j
    simp [foldEval, Polynomial.eval_add, Pi.add_apply]
  map_smul' c f := by
    funext i j
    simp [foldEval, Polynomial.eval_smul, Pi.smul_apply, smul_eq_mul]

/-- The `(s, γ)`-folded Reed–Solomon code of dimension `k` at `α`: the
image of the polynomials of degree `< k` under the encoding map. -/
noncomputable def frsCode (γ : F) (s : ℕ) {n : ℕ} (α : Fin n → F) (k : ℕ) :
    Submodule F (Fin n → Fin s → F) :=
  (Polynomial.degreeLT F k).map (frsEncodeLM γ s α)

-- END OF FIXED PART — auxiliary definitions and lemmas may be added below,

section

/-- The statement of the official slot `frs_list_decodable_capacity`, verbatim (with the section variables it uses and its hypotheses as `∀` binders). A claim PR proves this proposition. -/
def _root_.Pool.Task.Main : Prop :=
  ∀ {F : Type*} [Field F] [Fintype F] [DecidableEq F] (γ : F) (hγ : IsGenerator γ) {N k s L n : ℕ} (ε : ℚ) (hε : 0 < ε)
    (hk : 1 ≤ k) (hkN : k < N) (hsN : s ∣ N) (hn : n = N / s)
    (hqn : n < Fintype.card F)
    (hL : (1 - (k : ℚ) / (N : ℚ) - ε) / ε < (L : ℚ))
    (hs : (L : ℚ) * ((L : ℚ) - 1) * ((k : ℚ) / (N : ℚ)) /
          (ε * (L : ℚ) - (1 - (k : ℚ) / (N : ℚ) - ε)) + ((L : ℚ) - 1) <
        (s : ℚ))
    {α : Fin n → F} (hα : Appropriate γ s α),
    ListDecodable (frsCode γ s α k) (1 - (k : ℚ) / (N : ℚ) - ε) (L : ℚ)

end

end FoldedRSGSB

-- ===== pool module Pool.P0004.Nullity =====
section

namespace Pool.P0004.Nullity

open Module Finset

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
variable {m : ℕ} (v : Fin m → V)

/-- affine dimension of the points indexed by `Q` -/
noncomputable def ad (Q : Finset (Fin m)) : ℕ :=
  finrank F (vectorSpan F (v '' (Q : Set (Fin m))))

theorem fd (Q : Finset (Fin m)) : FiniteDimensional F (vectorSpan F (v '' (Q : Set (Fin m)))) :=
  finiteDimensional_vectorSpan_of_finite F (Q.finite_toSet.image v)

theorem ad_le_card (Q : Finset (Fin m)) : ad (F := F) v Q ≤ Q.card - 1 := by
  classical
  rcases Q.eq_empty_or_nonempty with h | h
  · subst h; simp [ad, vectorSpan_empty]
  · have hc : Q.card = (Q.card - 1) + 1 := (Nat.sub_add_cancel h.card_pos).symm
    unfold ad
    have := finrank_vectorSpan_image_finset_le F v Q hc
    rwa [coe_image] at this

theorem ad_mono {Q Q' : Finset (Fin m)} (h : Q ⊆ Q') : ad (F := F) v Q ≤ ad (F := F) v Q' := by
  haveI := fd (F := F) v Q'
  unfold ad
  apply Submodule.finrank_mono
  apply vectorSpan_mono
  intro x hx
  simp only [coe_image, Set.mem_image, mem_coe] at hx ⊢
  obtain ⟨a, ha, rfl⟩ := hx
  exact ⟨a, h ha, rfl⟩

/-- nullity -/
noncomputable def nu (Q : Finset (Fin m)) : ℚ := ((Q.card - 1 : ℕ) : ℚ) - ad (F := F) v Q

theorem nu_nonneg (Q : Finset (Fin m)) : 0 ≤ nu (F := F) v Q := by
  unfold nu
  have := ad_le_card (F := F) v Q
  have : ((ad (F := F) v Q : ℕ) : ℚ) ≤ ((Q.card - 1 : ℕ) : ℚ) := by exact_mod_cast this
  linarith

/-- If `p` is outside the affine span of `H`, and `h ∈ T ⊆ H`, then adding `p` raises the dimension. -/
theorem ad_lt_of_not_mem {T T' H : Finset (Fin m)} (hTH : T ⊆ H) (hTT' : T ⊆ T')
    {p h : Fin m} (hp : p ∈ T') (hh : h ∈ T)
    (hpH : v p ∉ affineSpan F (v '' (H : Set (Fin m)))) :
    ad (F := F) v T + 1 ≤ ad (F := F) v T' := by
  classical
  haveI := fd (F := F) v T'
  have hle : vectorSpan F (v '' (T : Set (Fin m))) ≤ vectorSpan F (v '' (T' : Set (Fin m))) := by
    apply vectorSpan_mono
    intro x hx
    simp only [coe_image, Set.mem_image, mem_coe] at hx ⊢
    obtain ⟨a, ha, rfl⟩ := hx
    exact ⟨a, hTT' ha, rfl⟩
  by_contra hlt
  push_neg at hlt
  have heq := Submodule.eq_of_le_of_finrank_le hle (by unfold ad at hlt; omega)
  have hmem : v p -ᵥ v h ∈ vectorSpan F (v '' (T' : Set (Fin m))) :=
    vsub_mem_vectorSpan F (by simp; exact ⟨p, hp, rfl⟩) (by simp; exact ⟨h, hTT' hh, rfl⟩)
  rw [← heq] at hmem
  have hmem2 : v p -ᵥ v h ∈ (affineSpan F (v '' (H : Set (Fin m)))).direction := by
    rw [direction_affineSpan]
    refine vectorSpan_mono F ?_ hmem
    intro x hx
    simp only [coe_image, Set.mem_image, mem_coe] at hx ⊢
    obtain ⟨a, ha, rfl⟩ := hx
    exact ⟨a, hTH ha, rfl⟩
  have hhmem : v h ∈ affineSpan F (v '' (H : Set (Fin m))) :=
    mem_affineSpan F (by simp; exact ⟨h, hTH hh, rfl⟩)
  have := AffineSubspace.vadd_mem_of_mem_direction hmem2 hhmem
  rw [vsub_vadd] at this
  exact hpH this

/-- Existence of a "hyperplane" `H ⊆ Q`. -/
theorem exists_hyperplane (hv : Function.Injective v) {Q : Finset (Fin m)} (hQ : 2 ≤ Q.card) :
    ∃ H ⊆ Q, H.Nonempty ∧ (Q \ H).Nonempty ∧
      (∀ p ∈ Q \ H, v p ∉ affineSpan F (v '' (H : Set (Fin m)))) ∧
      ad (F := F) v Q ≤ ad (F := F) v H + 1 := by
  classical
  set A := Q.powerset.filter
    (fun H : Finset (Fin m) => affineSpan F (v '' (H : Set (Fin m))) ≠ affineSpan F (v '' (Q : Set (Fin m)))) with hA
  -- singletons are in A
  obtain ⟨q, hq, q', hq', hqq'⟩ : ∃ q ∈ Q, ∃ q' ∈ Q, q ≠ q' := by
    obtain ⟨q, hq⟩ : Q.Nonempty := card_pos.mp (by omega)
    obtain ⟨q', hq', hne⟩ := exists_mem_ne (by omega : 1 < Q.card) q
    exact ⟨q, hq, q', hq', hne.symm⟩
  have hsing : ({q} : Finset (Fin m)) ∈ A := by
    rw [hA, mem_filter, mem_powerset]
    refine ⟨by simpa using hq, ?_⟩
    intro heq
    have : v q' ∈ affineSpan F (v '' (({q} : Finset (Fin m)) : Set (Fin m))) := by
      rw [heq]; exact mem_affineSpan F (by simp; exact ⟨q', hq', rfl⟩)
    simp only [coe_singleton, Set.image_singleton, AffineSubspace.mem_affineSpan_singleton] at this
    exact hqq' (hv this).symm
  obtain ⟨H, hHA, hmax⟩ := A.exists_max_image card ⟨_, hsing⟩
  rw [hA, mem_filter, mem_powerset] at hHA
  obtain ⟨hHQ, hHspan⟩ := hHA
  have hHne : H.Nonempty := by
    have := hmax _ hsing
    rw [card_singleton] at this
    exact card_pos.mp (by omega)
  have hCne : (Q \ H).Nonempty := by
    rw [sdiff_nonempty]
    intro hQH
    exact hHspan (by rw [subset_antisymm hHQ hQH])
  -- adding any outside point gives the full span
  have hins : ∀ p ∈ Q \ H, affineSpan F (v '' ((insert p H : Finset (Fin m)) : Set (Fin m))) =
      affineSpan F (v '' (Q : Set (Fin m))) := by
    intro p hp
    rw [mem_sdiff] at hp
    by_contra hne
    have hmem : insert p H ∈ A := by
      rw [hA, mem_filter, mem_powerset]
      exact ⟨insert_subset hp.1 hHQ, hne⟩
    have := hmax _ hmem
    rw [card_insert_of_notMem hp.2] at this
    omega
  refine ⟨H, hHQ, hHne, hCne, ?_, ?_⟩
  · intro p hp hpH
    apply hHspan
    rw [← hins p hp, coe_insert, Set.image_insert_eq]
    exact (affineSpan_insert_eq_affineSpan F hpH).symm
  · obtain ⟨p, hp⟩ := hCne
    have h1 : ad (F := F) v Q = ad (F := F) v (insert p H) := by
      unfold ad
      rw [← direction_affineSpan, ← hins p hp, direction_affineSpan]
    rw [h1]
    unfold ad
    rw [coe_insert, Set.image_insert_eq]
    haveI := fd (F := F) v H
    exact finrank_vectorSpan_insert_le_set F _ _


theorem nu_block {S Q H : Finset (Fin m)} (hHQ : H ⊆ Q)
    (hout : ∀ p ∈ Q \ H, v p ∉ affineSpan F (v '' (H : Set (Fin m)))) :
    nu (F := F) v (S ∩ Q) ≤ nu (F := F) v (S ∩ H) + (((S ∩ (Q \ H)).card - 1 : ℕ) : ℚ) := by
  classical
  have hunion : S ∩ Q = (S ∩ H) ∪ (S ∩ (Q \ H)) := by
    ext x; simp only [mem_inter, mem_union, mem_sdiff]
    constructor
    · rintro ⟨h1, h2⟩; by_cases hx : x ∈ H
      · exact Or.inl ⟨h1, hx⟩
      · exact Or.inr ⟨h1, h2, hx⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2, _⟩)
      · exact ⟨h1, hHQ h2⟩
      · exact ⟨h1, h2⟩
  have hdisj : Disjoint (S ∩ H) (S ∩ (Q \ H)) := by
    rw [disjoint_left]; intro x h1 h2
    simp only [mem_inter, mem_sdiff] at h1 h2
    exact h2.2.2 h1.2
  have hcard : (S ∩ Q).card = (S ∩ H).card + (S ∩ (Q \ H)).card := by
    rw [hunion, card_union_of_disjoint hdisj]
  have hadH := ad_le_card (F := F) v (S ∩ H)
  have hadQ := ad_le_card (F := F) v (S ∩ Q)
  have hadC := ad_le_card (F := F) v (S ∩ (Q \ H))
  unfold nu
  rcases (S ∩ (Q \ H)).eq_empty_or_nonempty with hC | hC
  · have : S ∩ Q = S ∩ H := by rw [hunion, hC, union_empty]
    rw [this, hC]; simp
  rcases (S ∩ H).eq_empty_or_nonempty with hH | hH
  · have : S ∩ Q = S ∩ (Q \ H) := by rw [hunion, hH, empty_union]
    have had0 : ad (F := F) v ∅ = 0 := by simp [ad]
    rw [this, hH, had0]; simp
  obtain ⟨p, hp⟩ := hC
  obtain ⟨h, hh⟩ := hH
  have hlt := ad_lt_of_not_mem (F := F) v (T := S ∩ H) (T' := S ∩ Q) (H := H)
    inter_subset_right (by rw [hunion]; exact subset_union_left)
    (by rw [hunion]; exact mem_union_right _ hp) hh
    (hout p (mem_inter.mp hp).2)
  have h1 : 1 ≤ (S ∩ H).card := card_pos.mpr ⟨h, hh⟩
  have h2 : 1 ≤ (S ∩ (Q \ H)).card := card_pos.mpr ⟨p, hp⟩
  rw [hcard]
  have e1 : (((S ∩ H).card + (S ∩ (Q \ H)).card - 1 : ℕ) : ℚ) =
      ((S ∩ H).card : ℚ) + (S ∩ (Q \ H)).card - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have e2 : (((S ∩ H).card - 1 : ℕ) : ℚ) = ((S ∩ H).card : ℚ) - 1 := by
    rw [Nat.cast_sub h1]; simp
  have e3 : (((S ∩ (Q \ H)).card - 1 : ℕ) : ℚ) = ((S ∩ (Q \ H)).card : ℚ) - 1 := by
    rw [Nat.cast_sub h2]; simp
  rw [e1, e2, e3]
  have : ((ad (F := F) v (S ∩ H) : ℕ) : ℚ) + 1 ≤ ((ad (F := F) v (S ∩ Q) : ℕ) : ℚ) := by
    exact_mod_cast hlt
  linarith

theorem nullity_bound (hv : Function.Injective v) {n : ℕ} (S : Fin n → Finset (Fin m)) {c : ℚ}
    (hc : 0 ≤ c)
    (hSD : ∀ Q : Finset (Fin m), (∑ i, (ad (F := F) v (S i ∩ Q) : ℚ)) ≤ ad (F := F) v Q * c) :
    ∀ Q : Finset (Fin m), (∑ i, nu (F := F) v (S i ∩ Q)) ≤ nu (F := F) v Q * c := by
  classical
  intro Q
  induction' hN : Q.card using Nat.strong_induction_on with N ih generalizing Q
  by_cases h2 : 2 ≤ Q.card
  · obtain ⟨H, hHQ, hHne, hCne, hout, hadQ⟩ := exists_hyperplane (F := F) v hv h2
    have hcardQ : Q.card = H.card + (Q \ H).card := by
      rw [card_sdiff_of_subset hHQ]; have := card_le_card hHQ; omega
    have hH1 : 1 ≤ H.card := card_pos.mpr hHne
    have hC1 : 1 ≤ (Q \ H).card := card_pos.mpr hCne
    have ihH := ih H.card (by omega) H rfl
    have ihC := ih (Q \ H).card (by omega) (Q \ H) rfl
    have hSDC := hSD (Q \ H)
    have hblock : ∀ i, nu (F := F) v (S i ∩ Q) ≤ nu (F := F) v (S i ∩ H) +
        (ad (F := F) v (S i ∩ (Q \ H)) : ℚ) + nu (F := F) v (S i ∩ (Q \ H)) := by
      intro i
      have := nu_block (F := F) v (S := S i) hHQ hout
      unfold nu at this ⊢
      linarith
    have hsum := Finset.sum_le_sum (fun i (_ : i ∈ (univ : Finset (Fin n))) => hblock i)
    rw [sum_add_distrib, sum_add_distrib] at hsum
    have key : nu (F := F) v H + ad (F := F) v (Q \ H) + nu (F := F) v (Q \ H) ≤
        nu (F := F) v Q := by
      unfold nu
      rw [hcardQ, Nat.cast_sub (show 1 ≤ H.card + (Q \ H).card by omega), Nat.cast_sub hH1,
        Nat.cast_sub hC1]
      push_cast
      have : ((ad (F := F) v Q : ℕ) : ℚ) ≤ ((ad (F := F) v H : ℕ) : ℚ) + 1 := by
        exact_mod_cast hadQ
      linarith
    calc (∑ i, nu (F := F) v (S i ∩ Q))
        ≤ nu (F := F) v H * c + ad (F := F) v (Q \ H) * c + nu (F := F) v (Q \ H) * c := by
          linarith
      _ = (nu (F := F) v H + ad (F := F) v (Q \ H) + nu (F := F) v (Q \ H)) * c := by ring
      _ ≤ nu (F := F) v Q * c := mul_le_mul_of_nonneg_right key hc
  · push_neg at h2
    have hterm : ∀ i, nu (F := F) v (S i ∩ Q) ≤ 0 := by
      intro i
      unfold nu
      have : (S i ∩ Q).card ≤ 1 := le_trans (card_le_card inter_subset_right) (by omega)
      have : (S i ∩ Q).card - 1 = 0 := by omega
      rw [this]; simp
    calc (∑ i, nu (F := F) v (S i ∩ Q)) ≤ ∑ _i : Fin n, (0 : ℚ) :=
          sum_le_sum (fun i _ => hterm i)
      _ = 0 := by simp
      _ ≤ nu (F := F) v Q * c := mul_nonneg (nu_nonneg (F := F) v Q) hc

/-- The combinatorial conclusion. -/
theorem sum_card_sub_one_le (hv : Function.Injective v) {n : ℕ} (S : Fin n → Finset (Fin m))
    {c : ℚ} (hc : 0 ≤ c)
    (hSD : ∀ Q : Finset (Fin m), (∑ i, (ad (F := F) v (S i ∩ Q) : ℚ)) ≤ ad (F := F) v Q * c) :
    (∑ i, (((S i).card - 1 : ℕ) : ℚ)) ≤ ((m - 1 : ℕ) : ℚ) * c := by
  classical
  have h1 := nullity_bound (F := F) v hv S hc hSD univ
  have h2 := hSD univ
  simp only [inter_univ] at h1 h2
  have e : ∀ X : Finset (Fin m), (((X.card - 1 : ℕ)) : ℚ) =
      (ad (F := F) v X : ℚ) + nu (F := F) v X := by
    intro X; unfold nu; ring
  calc (∑ i, (((S i).card - 1 : ℕ) : ℚ))
      = (∑ i, (ad (F := F) v (S i) : ℚ)) + ∑ i, nu (F := F) v (S i) := by
        rw [← sum_add_distrib]; exact sum_congr rfl (fun i _ => e _)
    _ ≤ ad (F := F) v univ * c + nu (F := F) v univ * c := add_le_add h2 h1
    _ = ((((univ : Finset (Fin m)).card - 1 : ℕ)) : ℚ) * c := by rw [e univ]; ring
    _ = ((m - 1 : ℕ) : ℚ) * c := by rw [card_univ, Fintype.card_fin]

end Pool.P0004.Nullity
end

-- ===== pool module Pool.P0004.MatDvd =====
section

namespace Pool.P0004.MatDvd

open Polynomial Module Matrix

variable {F : Type*} [Field F]

theorem finrank_inf_ker_proj {u : ℕ} (W : Submodule F (Fin u → F)) (l : Fin u) :
    finrank F W ≤ finrank F (W ⊓ LinearMap.ker (LinearMap.proj l : (Fin u → F) →ₗ[F] F) :
      Submodule F (Fin u → F)) + 1 := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq W
    (LinearMap.ker (LinearMap.proj l : (Fin u → F) →ₗ[F] F))
  have h2 := LinearMap.finrank_range_add_finrank_ker (LinearMap.proj l : (Fin u → F) →ₗ[F] F)
  have h3 : finrank F (W ⊔ LinearMap.ker (LinearMap.proj l : (Fin u → F) →ₗ[F] F) :
        Submodule F (Fin u → F)) ≤ u := by
    have := Submodule.finrank_le (W ⊔ LinearMap.ker (LinearMap.proj l : (Fin u → F) →ₗ[F] F))
    simpa using this
  have h4 : finrank F (LinearMap.range (LinearMap.proj l : (Fin u → F) →ₗ[F] F)) ≤ 1 := by
    have := Submodule.finrank_le (LinearMap.range (LinearMap.proj l : (Fin u → F) →ₗ[F] F))
    simpa using this
  simp only [Module.finrank_fin_fun] at h2
  omega

/-- If a `t`-dimensional space of constant vectors `c` has `M c` vanishing at `a`
(entrywise), then `(X - a)^t` divides `det M`. -/
theorem pow_dvd_det {u : ℕ} (a : F) :
    ∀ (t : ℕ) (M : Matrix (Fin u) (Fin u) F[X]) (W : Submodule F (Fin u → F)),
      t ≤ finrank F W →
      (∀ c ∈ W, ∀ j, ((M *ᵥ fun l => C (c l)) j).eval a = 0) →
      (X - C a) ^ t ∣ M.det := by
  intro t
  induction t with
  | zero => intro M W _ _; simp
  | succ t ih =>
    intro M W ht hW
    have hne : W ≠ ⊥ := by
      intro h; rw [h, finrank_bot] at ht; omega
    obtain ⟨c, hcW, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    obtain ⟨l, hl⟩ : ∃ l, c l ≠ 0 := by
      by_contra h; push Not at h; exact hc0 (funext h)
    set col : Fin u → F[X] := fun j => ∑ i, (C (c i)) • M j i with hcol
    have hdet1 : (M.updateCol l col).det = C (c l) * M.det := by
      rw [hcol, det_updateCol_sum]; rfl
    have hroot : ∀ j, (col j).IsRoot a := by
      intro j
      have := hW c hcW j
      simp only [mulVec, dotProduct] at this
      simp only [hcol, IsRoot]
      convert this using 2
      apply Finset.sum_congr rfl; intro i _; rw [smul_eq_mul, mul_comm]
    set w : Fin u → F[X] := fun j => col j /ₘ (X - C a) with hw
    have hcolw : col = (X - C a) • w := by
      funext j
      simp only [Pi.smul_apply, smul_eq_mul, hw]
      exact ((mul_divByMonic_eq_iff_isRoot).mpr (hroot j)).symm
    have hdet2 : (M.updateCol l col).det = (X - C a) * (M.updateCol l w).det := by
      rw [hcolw, det_updateCol_smul]
    have hW' : t ≤ finrank F (W ⊓ LinearMap.ker (LinearMap.proj l : (Fin u → F) →ₗ[F] F) :
        Submodule F (Fin u → F)) := by
      have := finrank_inf_ker_proj W l; omega
    have hW'prop : ∀ c' ∈ (W ⊓ LinearMap.ker (LinearMap.proj l : (Fin u → F) →ₗ[F] F) :
        Submodule F (Fin u → F)), ∀ j, (((M.updateCol l w) *ᵥ fun i => C (c' i)) j).eval a = 0 := by
      intro c' hc' j
      have hc'W : c' ∈ W := hc'.1
      have hc'l : c' l = 0 := hc'.2
      have heq : ((M.updateCol l w) *ᵥ fun i => C (c' i)) j = (M *ᵥ fun i => C (c' i)) j := by
        simp only [mulVec, dotProduct]
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : i = l
        · subst hi; simp [hc'l]
        · simp [hi]
      rw [heq]; exact hW c' hc'W j
    have hdvd := ih (M.updateCol l w) _ hW' hW'prop
    have : (X - C a) ^ (t + 1) ∣ C (c l) * M.det := by
      rw [← hdet1, hdet2, pow_succ, mul_comm ((X - C a) ^ t)]
      exact mul_dvd_mul_left _ hdvd
    have hu : IsUnit (C (c l)) := isUnit_C.mpr (Ne.isUnit hl)
    exact (hu.dvd_mul_left).mp this

end Pool.P0004.MatDvd
end

-- ===== pool module Pool.P0004.Wronskian =====
section

namespace Pool.P0004.Wronskian

open Polynomial Module Matrix Finset

variable {F : Type*} [Field F]

/-- Polynomials with pairwise distinct degrees are linearly independent. -/
theorem linInd_of_natDegree_inj {ι : Type*} (e : ι → F[X]) (he : ∀ l, e l ≠ 0)
    (hinj : Function.Injective fun l => (e l).natDegree) : LinearIndependent F e := by
  classical
  rw [linearIndependent_iff']
  intro s c hsum i hi
  by_contra hci
  obtain ⟨i0, hi0, hmax⟩ := (s.filter (fun x => c x ≠ 0)).exists_max_image
    (fun x => (e x).natDegree) ⟨i, mem_filter.mpr ⟨hi, hci⟩⟩
  rw [mem_filter] at hi0
  have hc := congrArg (fun p => coeff p (e i0).natDegree) hsum
  simp only [finset_sum_coeff, coeff_smul, smul_eq_mul, coeff_zero] at hc
  rw [Finset.sum_eq_single i0] at hc
  · rw [coeff_natDegree] at hc
    exact (mul_ne_zero hi0.2 (leadingCoeff_ne_zero.mpr (he i0))) hc
  · intro x hx hxi0
    by_cases hcx : c x = 0
    · simp [hcx]
    · have hle := hmax x (mem_filter.mpr ⟨hx, hcx⟩)
      have hne : (e x).natDegree ≠ (e i0).natDegree := fun h => hxi0 (hinj h)
      rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_ne hle hne), mul_zero]
  · intro h; exact absurd hi0.1 h

/-- An "echelon" family: `finrank U` nonzero elements of `U` with distinct degrees `< k`. -/
theorem exists_echelon {k : ℕ} (U : Submodule F F[X]) (hU : U ≤ degreeLT F k)
    [FiniteDimensional F U] :
    ∃ (e : Fin (finrank F U) → F[X]) (d : Fin (finrank F U) → ℕ),
      (∀ l, e l ∈ U) ∧ (∀ l, e l ≠ 0) ∧ (∀ l, (e l).natDegree = d l) ∧
      Function.Injective d ∧ (∀ l, d l < k) := by
  classical
  set D : Finset ℕ := (range k).filter (fun d => ∃ g ∈ U, g ≠ 0 ∧ g.natDegree = d) with hD
  have hcard : finrank F U ≤ D.card := by
    let Φ : U →ₗ[F] (D → F) :=
      { toFun := fun g d => (g : F[X]).coeff d
        map_add' := by intro x y; funext d; simp
        map_smul' := by intro r x; funext d; simp }
    have hinj : Function.Injective Φ := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro g hg
      by_contra hg0
      have hg0' : (g : F[X]) ≠ 0 := fun h => hg0 (Subtype.ext h)
      have hdeg : (g : F[X]).natDegree < k := by
        have := hU g.2
        rw [mem_degreeLT] at this
        exact (natDegree_lt_iff_degree_lt hg0').mpr this
      have hmem : (g : F[X]).natDegree ∈ D := by
        rw [hD, mem_filter]
        exact ⟨mem_range.mpr hdeg, g, g.2, hg0', rfl⟩
      have := congrFun hg ⟨_, hmem⟩
      simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at this
      rw [coeff_natDegree] at this
      exact hg0' (leadingCoeff_eq_zero.mp this)
    have := LinearMap.finrank_le_finrank_of_injective hinj
    rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at this
  have hg : ∀ d : D, ∃ g ∈ U, g ≠ 0 ∧ g.natDegree = d := by
    intro d
    exact (mem_filter.mp d.2).2
  choose G hGU hG0 hGd using hg
  let emb : Fin (finrank F U) ↪ D :=
    (Fin.castLEEmb hcard).trans D.equivFin.symm.toEmbedding
  refine ⟨fun l => G (emb l), fun l => (emb l : ℕ), fun l => hGU _, fun l => hG0 _,
    fun l => hGd _, ?_, ?_⟩
  · intro a b hab
    exact emb.injective (Subtype.ext hab)
  · intro l
    exact mem_range.mp (mem_filter.mp (emb l).2).1

/-- The folded Wronskian matrix. -/
noncomputable def wmat {u : ℕ} (γ : F) (e : Fin u → F[X]) : Matrix (Fin u) (Fin u) F[X] :=
  Matrix.of fun j l => (e l).comp (C (γ ^ (j : ℕ)) * X)

theorem natDegree_comp_le' (p : F[X]) (r : F) : (p.comp (C r * X)).natDegree ≤ p.natDegree := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [comp_C_mul_X_coeff, coeff_eq_zero_of_natDegree_lt (by exact_mod_cast hN), zero_mul]

theorem coeff_prod_of_natDegree_le' {ι : Type*} (s : Finset ι) (p : ι → F[X]) (d : ι → ℕ)
    (h : ∀ i ∈ s, (p i).natDegree ≤ d i) :
    (∏ i ∈ s, p i).coeff (∑ i ∈ s, d i) = ∏ i ∈ s, (p i).coeff (d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [prod_insert has, sum_insert has, prod_insert has]
    have h1 : (p a).natDegree ≤ d a := h a (mem_insert_self a s)
    have h2 : (∏ i ∈ s, p i).natDegree ≤ ∑ i ∈ s, d i :=
      le_trans (natDegree_prod_le _ _) (sum_le_sum fun i hi => h i (mem_insert_of_mem hi))
    rw [coeff_mul_add_eq_of_natDegree_le h1 h2, ih (fun i hi => h i (mem_insert_of_mem hi))]

theorem det_wmat_ne_zero {u : ℕ} (γ : F) (e : Fin u → F[X]) (d : Fin u → ℕ)
    (he : ∀ l, e l ≠ 0) (hd : ∀ l, (e l).natDegree = d l)
    (hinj : Function.Injective fun l => γ ^ d l) : (wmat γ e).det ≠ 0 := by
  classical
  intro h0
  have hc := congrArg (fun p => coeff p (∑ l, d l)) h0
  simp only [coeff_zero] at hc
  rw [det_apply'] at hc
  simp only [finset_sum_coeff] at hc
  have hterm : ∀ σ : Equiv.Perm (Fin u),
      ((Equiv.Perm.sign σ : ℤ) * ∏ l, wmat γ e (σ l) l : F[X]).coeff (∑ l, d l) =
      ((Equiv.Perm.sign σ : ℤ) : F) * ∏ l, ((e l).leadingCoeff * (γ ^ ((σ l : Fin u) : ℕ)) ^ d l) := by
    intro σ
    rw [← C_eq_intCast, coeff_C_mul, coeff_prod_of_natDegree_le' _ _ d]
    · congr 1
      apply prod_congr rfl
      intro l _
      simp only [wmat, of_apply, comp_C_mul_X_coeff]
      rw [← hd l, coeff_natDegree]
    · intro l _
      simp only [wmat, of_apply]
      exact (natDegree_comp_le' _ _).trans (hd l).le
  simp only [hterm] at hc
  set N : Matrix (Fin u) (Fin u) F :=
    Matrix.of fun j l => (e l).leadingCoeff * (γ ^ (j : ℕ)) ^ d l with hN
  have hdetN : N.det = 0 := by
    rw [det_apply']
    simpa [hN] using hc
  have hN2 : N = (vandermonde fun l => γ ^ d l)ᵀ * diagonal fun l => (e l).leadingCoeff := by
    ext j l
    simp only [hN, of_apply, mul_diagonal, transpose_apply, vandermonde_apply]
    rw [← pow_mul, ← pow_mul, mul_comm (d l), mul_comm]
  rw [hN2, det_mul, det_transpose, det_diagonal] at hdetN
  rcases mul_eq_zero.mp hdetN with h | h
  · exact (det_vandermonde_ne_zero_iff.mpr hinj) h
  · rw [prod_eq_zero_iff] at h
    obtain ⟨l, _, hl⟩ := h
    exact he l (leadingCoeff_eq_zero.mp hl)

theorem natDegree_det_wmat_le {u : ℕ} (γ : F) (e : Fin u → F[X]) (D : ℕ)
    (hD : ∀ l, (e l).natDegree ≤ D) : (wmat γ e).det.natDegree ≤ u * D := by
  classical
  rw [det_apply']
  apply natDegree_sum_le_of_forall_le
  intro σ _
  refine (natDegree_mul_le).trans ?_
  rw [natDegree_intCast, zero_add]
  refine (natDegree_prod_le _ _).trans ?_
  calc ∑ l, (wmat γ e (σ l) l).natDegree ≤ ∑ _l : Fin u, D := by
        apply sum_le_sum; intro l _
        simp only [wmat, of_apply]
        exact (natDegree_comp_le' _ _).trans (hD l)
    _ = u * D := by simp

theorem sum_rootMultiplicity_le (p : F[X]) (hp : p ≠ 0) (Z : Finset F) :
    ∑ a ∈ Z, p.rootMultiplicity a ≤ p.natDegree := by
  classical
  calc ∑ a ∈ Z, p.rootMultiplicity a = ∑ a ∈ Z, p.roots.count a := by
        apply sum_congr rfl; intro a _; rw [count_roots]
    _ ≤ ∑ a ∈ Z ∪ p.roots.toFinset, p.roots.count a :=
        sum_le_sum_of_subset subset_union_left
    _ = ∑ a ∈ p.roots.toFinset, p.roots.count a := by
        symm; apply sum_subset subset_union_right
        intro a _ ha
        rw [Multiset.mem_toFinset] at ha
        exact Multiset.count_eq_zero.mpr ha
    _ = Multiset.card p.roots := Multiset.toFinset_sum_count_eq _
    _ ≤ p.natDegree := card_roots' p

end Pool.P0004.Wronskian
end

-- ===== pool module Pool.P0004.GK =====
section

namespace Pool.P0004.GK

open Polynomial Module Matrix Finset Pool.P0004.Wronskian Pool.P0004.MatDvd

variable {F : Type*} [Field F]

/-- Polynomials vanishing on the block `a, γ a, …, γ^{s-1} a`. -/
def Kblk (γ : F) (s : ℕ) (a : F) : Submodule F F[X] where
  carrier := {g | ∀ j : Fin s, g.eval (γ ^ (j : ℕ) * a) = 0}
  add_mem' := by intro x y hx hy j; simp [hx j, hy j]
  zero_mem' := by intro j; simp
  smul_mem' := by intro r x hx j; simp [hx j]

theorem mem_Kblk {γ : F} {s : ℕ} {a : F} {g : F[X]} :
    g ∈ Kblk γ s a ↔ ∀ j : Fin s, g.eval (γ ^ (j : ℕ) * a) = 0 := Iff.rfl

/-- Guruswami–Kopparty subspace design property of folded RS evaluation points. -/
theorem gk {k s n : ℕ} (γ : F) (α : Fin n → F)
    (hγ : ∀ a b, a < k → b < k → γ ^ a = γ ^ b → a = b)
    (hα : Function.Injective fun ij : Fin s × Fin n => γ ^ (ij.1 : ℕ) * α ij.2)
    (U : Submodule F F[X]) (hU : U ≤ degreeLT F k) (hus : finrank F U ≤ s) :
    (s + 1 - finrank F U) * ∑ i, finrank F (U ⊓ Kblk γ s (α i) : Submodule F F[X]) ≤
      finrank F U * (k - 1) := by
  classical
  haveI : FiniteDimensional F (degreeLT F k) :=
    LinearEquiv.finiteDimensional (degreeLTEquiv F k).symm
  haveI : FiniteDimensional F U := Submodule.finiteDimensional_of_le hU
  rcases Nat.eq_zero_or_pos (finrank F U) with hu0 | hupos
  · have hbot : U = ⊥ := Submodule.finrank_eq_zero.mp hu0
    subst hbot
    simp
  obtain ⟨e, d, heU, he0, hed, hdinj, hdk⟩ := exists_echelon U hU
  have hli : LinearIndependent F e := linInd_of_natDegree_inj e he0
    (by intro a b h; apply hdinj; simpa [hed] using h)
  let e' : Fin (finrank F U) → U := fun l => ⟨e l, heU l⟩
  have hli' : LinearIndependent F e' := by
    apply LinearIndependent.of_comp U.subtype
    exact hli
  let B := basisOfLinearIndependentOfCardEqFinrank' e' hli' (by simp)
  let L : (Fin (finrank F U) → F) →ₗ[F] F[X] := U.subtype ∘ₗ B.equivFun.symm.toLinearMap
  have hL : ∀ c, L c = ∑ l, c l • e l := by
    intro c
    simp only [L, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
      Basis.equivFun_symm_apply, Submodule.coe_subtype, Submodule.coe_sum, Submodule.coe_smul, B,
      coe_basisOfLinearIndependentOfCardEqFinrank', e']
  have hrange : LinearMap.range L = U := by
    rw [LinearMap.range_comp, LinearEquiv.range, Submodule.map_top, Submodule.range_subtype]
  set W := (wmat γ e).det with hWdef
  have hWne : W ≠ 0 := det_wmat_ne_zero γ e d he0 hed
    (by intro a b h; exact hdinj (hγ _ _ (hdk a) (hdk b) h))
  have hWdeg : W.natDegree ≤ finrank F U * (k - 1) :=
    natDegree_det_wmat_le γ e (k - 1) (fun l => by rw [hed]; have := hdk l; omega)
  -- multiplicity at each root
  have hmult : ∀ i : Fin n, ∀ j0 ∈ range (s + 1 - finrank F U),
      finrank F (U ⊓ Kblk γ s (α i) : Submodule F F[X]) ≤
        W.rootMultiplicity (γ ^ j0 * α i) := by
    intro i j0 hj0
    rw [mem_range] at hj0
    rw [le_rootMultiplicity_iff hWne]
    apply pow_dvd_det _ _ (wmat γ e) (Submodule.comap L (Kblk γ s (α i)))
    · have : (U ⊓ Kblk γ s (α i) : Submodule F F[X]) =
          Submodule.map L (Submodule.comap L (Kblk γ s (α i))) := by
        rw [Submodule.map_comap_eq, hrange]
      rw [this]
      exact Submodule.finrank_map_le _ _
    · intro c hc j
      rw [Submodule.mem_comap, mem_Kblk] at hc
      have hjs : (j : ℕ) + j0 < s := by have := j.2; omega
      have h0 := hc ⟨(j : ℕ) + j0, hjs⟩
      rw [hL] at h0
      simp only [mulVec, dotProduct, wmat, of_apply, eval_finset_sum, eval_mul, eval_C,
        eval_comp, eval_X] at h0 ⊢
      simp only [eval_smul, smul_eq_mul] at h0
      rw [← h0]
      apply sum_congr rfl
      intro l _
      rw [mul_comm, pow_add, mul_assoc]
  -- distinct roots
  set T := (range (s + 1 - finrank F U)) ×ˢ (univ : Finset (Fin n)) with hT
  let f : ℕ × Fin n → F := fun x => γ ^ x.1 * α x.2
  have hfinj : Set.InjOn f T := by
    intro x hx y hy hxy
    rw [hT, coe_product, Set.mem_prod, mem_coe, mem_range] at hx hy
    have h1 : x.1 < s := by omega
    have h2 : y.1 < s := by omega
    have := @hα ⟨⟨x.1, h1⟩, x.2⟩ ⟨⟨y.1, h2⟩, y.2⟩ hxy
    simp only [Prod.mk.injEq, Fin.mk.injEq] at this
    exact Prod.ext this.1 this.2
  have hsumT : (s + 1 - finrank F U) * ∑ i, finrank F (U ⊓ Kblk γ s (α i) : Submodule F F[X])
      = ∑ x ∈ T, finrank F (U ⊓ Kblk γ s (α x.2) : Submodule F F[X]) := by
    rw [hT, Finset.sum_product]
    have hc : ∀ x ∈ range (s + 1 - finrank F U),
        (∑ y : Fin n, finrank F (U ⊓ Kblk γ s (α (x, y).2) : Submodule F F[X])) =
        ∑ i, finrank F (U ⊓ Kblk γ s (α i) : Submodule F F[X]) := fun _ _ => rfl
    rw [Finset.sum_congr rfl hc, sum_const, card_range, smul_eq_mul]
  rw [hsumT]
  calc ∑ x ∈ T, finrank F (U ⊓ Kblk γ s (α x.2) : Submodule F F[X])
      ≤ ∑ x ∈ T, W.rootMultiplicity (f x) := by
        apply sum_le_sum
        intro x hx
        rw [hT, mem_product] at hx
        exact hmult x.2 x.1 hx.1
    _ = ∑ a ∈ T.image f, W.rootMultiplicity a := by
        rw [sum_image (fun x hx y hy h => hfinj hx hy h)]
    _ ≤ W.natDegree := sum_rootMultiplicity_le W hWne _
    _ ≤ finrank F U * (k - 1) := hWdeg

end Pool.P0004.GK
end

-- ===== pool module Pool.P0004.Main =====
section

namespace Pool.P0004.Main

open FoldedRSGSB Polynomial Module Finset Pool.P0004.GK Pool.P0004.Nullity

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

theorem gamma_pow_inj (γ : F) (hγ : IsGenerator γ) {k : ℕ} (hk : k < Fintype.card F) :
    ∀ a b, a < k → b < k → γ ^ a = γ ^ b → a = b := by
  suffices H : ∀ a b, a < b → b < k → γ ^ a ≠ γ ^ b by
    intro a b ha hb hab
    rcases lt_trichotomy a b with h | h | h
    · exact absurd hab (H a b h hb)
    · exact h
    · exact absurd hab.symm (H b a h ha)
  intro a b hab hb heq
  by_cases hγ0 : γ = 0
  · have h1 : ∀ x : F, x ≠ 0 → x = 1 := by
      intro x hx
      obtain ⟨i, hi⟩ := hγ x hx
      rw [hγ0] at hi
      rcases Nat.eq_zero_or_pos i with h | h
      · rw [h, pow_zero] at hi; exact hi.symm
      · rw [zero_pow h.ne'] at hi; exact absurd hi.symm hx
    have hcard : Fintype.card F ≤ 2 := by
      have hsub : (univ : Finset F) ⊆ {0, 1} := by
        intro x _
        by_cases hx : x = 0
        · simp [hx]
        · simp [h1 x hx]
      calc Fintype.card F = (univ : Finset F).card := rfl
        _ ≤ ({0, 1} : Finset F).card := card_le_card hsub
        _ ≤ 2 := card_le_two
    omega
  · have he0 : 0 < b - a := by omega
    have hγe : γ ^ (b - a) = 1 := by
      have hb' : γ ^ b = γ ^ a * γ ^ (b - a) := by rw [← pow_add]; congr 1; omega
      rw [hb'] at heq
      have hγa : γ ^ a ≠ 0 := pow_ne_zero _ hγ0
      exact mul_left_cancel₀ hγa (heq.symm.trans (mul_one _).symm)
    have hcover : (univ.filter (fun x : F => x ≠ 0)) ⊆ (range (b - a)).image (fun i => γ ^ i) := by
      intro x hx
      rw [mem_filter] at hx
      obtain ⟨i, hi⟩ := hγ x hx.2
      rw [mem_image]
      refine ⟨i % (b - a), mem_range.mpr (Nat.mod_lt _ he0), ?_⟩
      rw [← hi]
      conv_rhs => rw [← Nat.mod_add_div i (b - a), pow_add, pow_mul, hγe, one_pow, mul_one]
    have h1 := card_le_card hcover
    have h2 := card_image_le (s := range (b - a)) (f := fun i => γ ^ i)
    rw [card_range] at h2
    have h3 : (univ.filter (fun x : F => x ≠ 0)).card = Fintype.card F - 1 := by
      rw [filter_ne' univ 0, card_erase_of_mem (mem_univ _), card_univ]
    omega


theorem sd_bound {k s n L m : ℕ} (γ : F) (α : Fin n → F)
    (hγ' : ∀ a b, a < k → b < k → γ ^ a = γ ^ b → a = b)
    (hα : Function.Injective fun ij : Fin s × Fin n => γ ^ (ij.1 : ℕ) * α ij.2)
    (fp : Fin m → F[X]) (hfp : ∀ l, fp l ∈ degreeLT F k) (S : Fin n → Finset (Fin m))
    (hS : ∀ i, ∀ l ∈ S i, ∀ l' ∈ S i, fp l - fp l' ∈ Kblk γ s (α i))
    (hm : m ≤ L + 1) (hLs : L ≤ s) (Q : Finset (Fin m)) :
    (∑ i, (ad (F := F) fp (S i ∩ Q) : ℚ)) ≤
      ad (F := F) fp Q * (((k - 1 : ℕ) : ℚ) / ((s + 1 - L : ℕ) : ℚ)) := by
  have hU : vectorSpan F (fp '' (Q : Set (Fin m))) ≤ degreeLT F k := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro x ⟨a, ha, b, hb, rfl⟩
    obtain ⟨l, _, rfl⟩ := ha
    obtain ⟨l', _, rfl⟩ := hb
    show fp l - fp l' ∈ _
    exact Submodule.sub_mem _ (hfp l) (hfp l')
  haveI := fd (F := F) fp Q
  have huL : ad (F := F) fp Q ≤ L := by
    have h1 := ad_le_card (F := F) fp Q
    have h2 : Q.card ≤ m := by
      calc Q.card ≤ (univ : Finset (Fin m)).card := card_le_univ Q
        _ = m := by simp
    omega
  have hgk := gk γ α hγ' hα _ hU (by unfold ad at huL; omega)
  have hblock : ∀ i, ad (F := F) fp (S i ∩ Q) ≤
      finrank F (vectorSpan F (fp '' (Q : Set (Fin m))) ⊓ Kblk γ s (α i) : Submodule F F[X]) := by
    intro i
    haveI : FiniteDimensional F
        (vectorSpan F (fp '' (Q : Set (Fin m))) ⊓ Kblk γ s (α i) : Submodule F F[X]) :=
      Submodule.finiteDimensional_of_le inf_le_left
    apply Submodule.finrank_mono
    rw [vectorSpan_def, Submodule.span_le]
    rintro x ⟨a, ha, b, hb, rfl⟩
    obtain ⟨l, hl, rfl⟩ := ha
    obtain ⟨l', hl', rfl⟩ := hb
    rw [coe_inter, Set.mem_inter_iff] at hl hl'
    refine Submodule.mem_inf.mpr ⟨?_, ?_⟩
    · exact vsub_mem_vectorSpan F ⟨l, hl.2, rfl⟩ ⟨l', hl'.2, rfl⟩
    · show fp l - fp l' ∈ _
      exact hS i l hl.1 l' hl'.1
  have hsum : (∑ i, ad (F := F) fp (S i ∩ Q)) ≤
      ∑ i, finrank F (vectorSpan F (fp '' (Q : Set (Fin m))) ⊓ Kblk γ s (α i) :
        Submodule F F[X]) := sum_le_sum fun i _ => hblock i
  have hnat : (s + 1 - L) * (∑ i, ad (F := F) fp (S i ∩ Q)) ≤ ad (F := F) fp Q * (k - 1) := by
    calc (s + 1 - L) * (∑ i, ad (F := F) fp (S i ∩ Q))
        ≤ (s + 1 - ad (F := F) fp Q) * ∑ i, finrank F (vectorSpan F (fp '' (Q : Set (Fin m))) ⊓
            Kblk γ s (α i) : Submodule F F[X]) :=
          Nat.mul_le_mul (by omega) hsum
      _ ≤ ad (F := F) fp Q * (k - 1) := hgk
  have hpos : (0 : ℚ) < ((s + 1 - L : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < s + 1 - L)
  rw [mul_div_assoc', le_div_iff₀ hpos]
  have : (((s + 1 - L) * (∑ i, ad (F := F) fp (S i ∩ Q)) : ℕ) : ℚ) ≤
      ((ad (F := F) fp Q * (k - 1) : ℕ) : ℚ) := by exact_mod_cast hnat
  push_cast at this
  linarith


theorem frs_main (γ : F) (hγ : IsGenerator γ) {N k s L n : ℕ} (ε : ℚ) (hε : 0 < ε)
    (hk : 1 ≤ k) (hkN : k < N) (hsN : s ∣ N) (hn : n = N / s)
    (hL : (1 - (k : ℚ) / (N : ℚ) - ε) / ε < (L : ℚ))
    (hs : (L : ℚ) * ((L : ℚ) - 1) * ((k : ℚ) / (N : ℚ)) /
          (ε * (L : ℚ) - (1 - (k : ℚ) / (N : ℚ) - ε)) + ((L : ℚ) - 1) <
        (s : ℚ))
    {α : Fin n → F} (hα : Appropriate γ s α) :
    ListDecodable (frsCode γ s α k) (1 - (k : ℚ) / (N : ℚ) - ε) (L : ℚ) := by
  -- basic arithmetic
  have hN0 : 0 < N := by omega
  have hs0 : 0 < s := by
    rcases Nat.eq_zero_or_pos s with h0 | h0
    · subst h0; rw [zero_dvd_iff] at hsN; omega
    · exact h0
  have hNsn : N = s * n := by rw [hn, Nat.mul_div_cancel' hsN]
  have hn0 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · rw [h0, mul_zero] at hNsn; omega
    · exact h0
  set R : ℚ := (k : ℚ) / (N : ℚ) with hR
  set ρ : ℚ := 1 - R - ε with hρ
  have hNq : (0 : ℚ) < N := by exact_mod_cast hN0
  have hkR : (k : ℚ) = R * s * n := by
    rw [hR, div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff hNq.ne']
    rw [hNsn]; push_cast; ring
  have hR0 : 0 ≤ R := div_nonneg (by positivity) hNq.le
  have hA : 0 < ε * L - ρ := by
    have := (div_lt_iff₀ hε).mp hL
    linarith
  have hLL : 0 ≤ (L : ℚ) * ((L : ℚ) - 1) := by
    rcases Nat.eq_zero_or_pos L with h0 | h0
    · simp [h0]
    · have : (1 : ℚ) ≤ L := by exact_mod_cast h0
      nlinarith
  have hfrac0 : 0 ≤ (L : ℚ) * ((L : ℚ) - 1) * R / (ε * L - ρ) :=
    div_nonneg (mul_nonneg hLL hR0) hA.le
  have hD : 0 < (s : ℚ) + 1 - L := by linarith
  have hLs : L ≤ s := by
    have : (L : ℚ) < s + 1 := by linarith
    have : L < s + 1 := by exact_mod_cast this
    omega
  -- injectivity of powers of γ below k
  have hcardF : s * n ≤ Fintype.card F := by
    have := Fintype.card_le_of_injective _ hα
    simpa using this
  have hγ' := gamma_pow_inj γ hγ (k := k) (by omega)
  -- the main argument
  classical
  intro y
  by_contra hcon
  push Not at hcon
  have hcardL := Nat.succ_le_of_lt (Nat.cast_lt.mp hcon)
  obtain ⟨sub, hsub, hsubcard⟩ := exists_subset_card_eq hcardL
  let cw : Fin (L + 1) → (Fin n → Fin s → F) := fun l =>
    (sub.equivFin.symm (Fin.cast hsubcard.symm l) : Fin n → Fin s → F)
  have hcw_inj : Function.Injective cw := by
    intro a b hab
    have := Subtype.ext hab
    have := sub.equivFin.symm.injective this
    exact Fin.cast_injective _ this
  have hcw_mem := fun l => mem_filter.mp (hsub (sub.equivFin.symm (Fin.cast hsubcard.symm l)).2)
  have hcw_code : ∀ l, cw l ∈ frsCode γ s α k := fun l => (hcw_mem l).2.1
  have hcw_dist : ∀ l, relDist y (cw l) ≤ ρ := fun l => (hcw_mem l).2.2
  have hpre : ∀ l, ∃ f ∈ degreeLT F k, frsEncodeLM γ s α f = cw l := by
    intro l
    exact Submodule.mem_map.mp (hcw_code l)
  choose fp hfpdeg hfpenc using hpre
  have hfp_inj : Function.Injective fp := by
    intro a b hab
    apply hcw_inj
    rw [← hfpenc a, ← hfpenc b, hab]
  let S : Fin n → Finset (Fin (L + 1)) := fun i => univ.filter fun l => cw l i = y i
  have hS : ∀ i, ∀ l ∈ S i, ∀ l' ∈ S i, fp l - fp l' ∈ Kblk γ s (α i) := by
    intro i l hl l' hl'
    rw [mem_filter] at hl hl'
    rw [mem_Kblk]
    intro j
    have e1 := congrFun (congrFun (hfpenc l) i) j
    have e2 := congrFun (congrFun (hfpenc l') i) j
    simp only [frsEncodeLM, LinearMap.coe_mk, AddHom.coe_mk, foldEval] at e1 e2
    rw [eval_sub, e1, e2, hl.2, hl'.2, sub_self]
  -- combinatorial bound
  have hcomb := sum_card_sub_one_le (F := F) fp hfp_inj S
    (c := ((k - 1 : ℕ) : ℚ) / ((s + 1 - L : ℕ) : ℚ)) (by positivity)
    (fun Q => sd_bound γ α hγ' hα fp hfpdeg S hS (le_refl _) hLs Q)
  -- counting
  have hagree : ∀ l, (1 - ρ) * n ≤ ((univ.filter fun i : Fin n => cw l i = y i).card : ℚ) := by
    intro l
    have hd := hcw_dist l
    unfold relDist at hd
    have hnq : (0 : ℚ) < n := by exact_mod_cast hn0
    rw [div_le_iff₀ hnq] at hd
    have hsplit := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
      (fun i => cw l i = y i)
    have hcongr : (univ.filter fun i : Fin n => ¬ (cw l i = y i)) =
        (univ.filter fun i : Fin n => y i ≠ cw l i) := by
      apply filter_congr; intro i _; exact ⟨fun h h' => h h'.symm, fun h h' => h h'.symm⟩
    rw [hcongr, card_univ, Fintype.card_fin] at hsplit
    have : (((univ.filter fun i : Fin n => cw l i = y i).card : ℕ) : ℚ) +
        ((univ.filter fun i : Fin n => y i ≠ cw l i).card : ℚ) = n := by exact_mod_cast hsplit
    linarith
  have hsumS : (∑ i, ((S i).card : ℚ)) =
      ∑ l : Fin (L + 1), ((univ.filter fun i : Fin n => cw l i = y i).card : ℚ) := by
    simp only [S, card_filter]
    push_cast
    exact sum_comm
  have hsumS2 : ((L : ℚ) + 1) * ((1 - ρ) * n) ≤ ∑ i, ((S i).card : ℚ) := by
    rw [hsumS]
    calc ((L : ℚ) + 1) * ((1 - ρ) * n) = ∑ _l : Fin (L + 1), (1 - ρ) * n := by
          simp [sum_const, card_univ, Fintype.card_fin]
      _ ≤ _ := sum_le_sum fun l _ => hagree l
  have hsub1 : ∀ i, ((S i).card : ℚ) - 1 ≤ (((S i).card - 1 : ℕ) : ℚ) := by
    intro i
    rcases Nat.eq_zero_or_pos (S i).card with h0 | h0
    · rw [h0]; simp
    · rw [Nat.cast_sub h0]; simp
  have hsum3 : (∑ i, ((S i).card : ℚ)) - n ≤ ∑ i, (((S i).card - 1 : ℕ) : ℚ) := by
    calc (∑ i, ((S i).card : ℚ)) - n = ∑ i : Fin n, (((S i).card : ℚ) - 1) := by
          rw [sum_sub_distrib]; simp
      _ ≤ _ := sum_le_sum fun i _ => hsub1 i
  -- final inequality
  have hc_eq : ((k - 1 : ℕ) : ℚ) / ((s + 1 - L : ℕ) : ℚ) = ((k : ℚ) - 1) / ((s : ℚ) + 1 - L) := by
    rw [Nat.cast_sub hk, Nat.cast_sub (by omega)]; push_cast; ring
  rw [hc_eq] at hcomb
  simp only [Nat.add_sub_cancel] at hcomb
  have hmain : (((L : ℚ) + 1) * (1 - ρ) - 1) * n ≤ L * ((k - 1) / (s + 1 - L)) := by
    nlinarith
  rw [← mul_div_assoc, le_div_iff₀ hD] at hmain
  have hnq : (0 : ℚ) < n := by exact_mod_cast hn0
  have h1 : (((L : ℚ) + 1) * (1 - ρ) - 1) * n * (s + 1 - L) ≤ L * R * s * n := by
    rw [hkR] at hmain
    have : (L : ℚ) * (R * s * n - 1) ≤ L * R * s * n := by
      have : (0 : ℚ) ≤ L := by positivity
      nlinarith
    linarith
  have h2 : (((L : ℚ) + 1) * (1 - ρ) - 1) * (s + 1 - L) ≤ L * R * s := by
    have : ((((L : ℚ) + 1) * (1 - ρ) - 1) * (s + 1 - L)) * n ≤ (L * R * s) * n := by
      linarith [h1]
    exact le_of_mul_le_mul_right this hnq
  have h3 : (L : ℚ) * ((L : ℚ) - 1) * R < (s + 1 - L) * (ε * L - ρ) := by
    have := hs
    have h' : (L : ℚ) * ((L : ℚ) - 1) * R / (ε * L - ρ) < s + 1 - L := by linarith
    rw [div_lt_iff₀ hA] at h'
    linarith
  have h4 : ((L : ℚ) + 1) * (1 - ρ) - 1 = (ε * L - ρ) + L * R := by
    rw [hρ]; ring
  rw [h4] at h2
  nlinarith

end Pool.P0004.Main

namespace Pool.P0004.Main

theorem main : Pool.Task.Main := by
  intro F _ _ _ γ hγ N k s L n ε hε hk hkN hsN hn hqn hL hs α hα
  exact frs_main γ hγ ε hε hk hkN hsN hn hL hs hα

end Pool.P0004.Main
end

-- ===== pool module Pool.P0004.Statement =====
section

namespace Pool.P0004

/-- The official statement `Pool.Task.Main`: explicit folded Reed–Solomon codes are
`(1 - R - ε, L)` list-decodable under the task's hypotheses. -/
theorem frs_list_decodable_capacity_claim : Pool.Task.Main :=
  Pool.P0004.Main.main

end Pool.P0004
end

namespace FoldedRSGSB
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
-- but the fixed part above and the main-theorem statement must not be
-- modified.

/-- The main theorem: for `ε > 0`, `1 ≤ k < N`, `s ∣ N`, `n = N / s`,
`q > n`, `R = k/N`, and any `L > (1−R−ε)/ε` and
`s > L·(L−1)·R/(εL−(1−R−ε)) + L − 1`, the folded RS code
`FRS^{(s,γ)}_{n,k}(α)` at appropriate evaluation points is
`(1 − R − ε, L)` list-decodable (deviations from the printed statement
documented in `tests/reference/concept-ledger.md`). -/
theorem frs_list_decodable_capacity
    (γ : F) (hγ : IsGenerator γ) {N k s L n : ℕ} (ε : ℚ) (hε : 0 < ε)
    (hk : 1 ≤ k) (hkN : k < N) (hsN : s ∣ N) (hn : n = N / s)
    (hqn : n < Fintype.card F)
    (hL : (1 - (k : ℚ) / (N : ℚ) - ε) / ε < (L : ℚ))
    (hs : (L : ℚ) * ((L : ℚ) - 1) * ((k : ℚ) / (N : ℚ)) /
          (ε * (L : ℚ) - (1 - (k : ℚ) / (N : ℚ) - ε)) + ((L : ℚ) - 1) <
        (s : ℚ))
    {α : Fin n → F} (hα : Appropriate γ s α) :
    ListDecodable (frsCode γ s α k) (1 - (k : ℚ) / (N : ℚ) - ε) (L : ℚ) := by
  -- CHECKPOINT frs_list_decodable_capacity BEGIN
  first | exact Pool.P0004.frs_list_decodable_capacity_claim | (apply Pool.P0004.frs_list_decodable_capacity_claim <;> assumption)
  -- CHECKPOINT frs_list_decodable_capacity END

end FoldedRSGSB
