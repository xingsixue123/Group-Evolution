import Pool.Prelude

/-!
# Filter-shrink lemma (core of Peng–Rubinstein's merge lemma, corrected)

Experts `Q` (linearly ordered by entry, monotone entry epochs `e`), epoch losses `c ∈ [0, Bc]`, end epoch `t₁`.
`Covered F j`: some path of present filter experts, switching only at entry epochs of filter experts, has loss over
`j`'s lifespan `[e j, t₁)` at most `j`'s loss plus 1. With `F` a random subset (each expert independently w.p. `p`),
`filterSet_card_le_whp` bounds the size of the filtered pool w.h.p.; `shrink_det` is the deterministic core and
`shrink_prob` the union bound.
-/

namespace Pool.P0040

open Finset

open scoped Classical
variable {α : Type*} [LinearOrder α]

section Defs
variable (e : α → ℕ) (c : α → ℕ → ℝ) (t₁ : ℕ) (Bc : ℝ)
/-- Loss of expert `i` over the epochs `[a, b)`. -/
noncomputable def segLoss (i : α) (a b : ℕ) : ℝ := ∑ u ∈ Ico a b, c i u
/-- `g` is an admissible benchmark path for `j` against `F`: at every epoch of `j`'s lifespan `[e j, t₁)` it
follows a filter expert other than `j` that has already entered, and it only switches at entry epochs of filter
experts (so its loss is a sum of losses over intervals between entry times, computable from pairwise interval
losses of the pool). -/
def IsPath (F : Finset α) (j : α) (g : ℕ → α) : Prop :=
  (∀ u ∈ Ico (e j) t₁, g u ∈ F ∧ g u ≠ j ∧ e (g u) ≤ u) ∧
    (∀ u, e j ≤ u → u + 1 < t₁ → g (u + 1) ≠ g u → ∃ f ∈ F, e f = u + 1)
/-- `j` is covered by `F`: some admissible path is not worse than `j` by more than `1`. -/
def Covered (F : Finset α) (j : α) : Prop :=
  ∃ g : ℕ → α, IsPath e t₁ F j g ∧ ∑ u ∈ Ico (e j) t₁, c (g u) u ≤ segLoss c j (e j) t₁ + 1
lemma segLoss_split (i : α) {a b d : ℕ} (hab : a ≤ b) (hbd : b ≤ d) :
    segLoss c i a d = segLoss c i a b + segLoss c i b d := by
  unfold segLoss
  rw [← sum_Ico_consecutive _ hab hbd]

end Defs

section Scan
variable (e : α → ℕ) (c : α → ℕ → ℝ) (t₁ : ℕ) (m : ℕ)
/-- Earlier experts of `W` that are comparable to `i` on `[e i, E)` up to margin `2^k`. -/
noncomputable def Dset (W : Finset α) (E k : ℕ) (i : α) : Finset α :=
  W.filter (fun j => j < i ∧ segLoss c j (e i) E - 2 ^ k ≤ segLoss c i (e i) E)
/-- Experts of `W` with at least `m` earlier comparable experts. -/
noncomputable def Rset (W : Finset α) (E k : ℕ) : Finset α :=
  W.filter (fun i => m ≤ (Dset e c W E k i).card)
/-- Experts of `W \ R` entering no earlier than `j` (other than `j`). -/
noncomputable def Oset (W : Finset α) (E k : ℕ) (j : α) : Finset α :=
  (W \ Rset e c m W E k).filter (fun i => e j ≤ e i ∧ i ≠ j)
/-- The next working set. -/
noncomputable def nextW (W : Finset α) (E k : ℕ) (j : α) : Finset α :=
  (((W \ Rset e c m W E k) \ Oset e c m W E k j).erase j) \ Dset e c W E k j
/-- The working set and the current segment start after following the pivots `τ`. -/
noncomputable def runState (Q : Finset α) : (k : ℕ) → (Fin k → α) → Finset α × ℕ
  | 0, _ => (Q, t₁)
  | k + 1, τ =>
    ((nextW e c m (runState Q k (Fin.init τ)).1 (runState Q k (Fin.init τ)).2 k (τ (Fin.last k))),
      e (τ (Fin.last k)))
/-- Bad event of type 1. -/
def Bad1 (Q : Finset α) (k : ℕ) (τ : Fin k → α) (i : α) (F : Finset α) : Prop :=
  i ∈ (runState e c t₁ m Q k τ).1 ∧
    m ≤ (Dset e c (runState e c t₁ m Q k τ).1 (runState e c t₁ m Q k τ).2 k i).card ∧
    Disjoint (Dset e c (runState e c t₁ m Q k τ).1 (runState e c t₁ m Q k τ).2 k i) F
/-- The elements of `W \ R` at or above `x`. -/
noncomputable def upSet (Q : Finset α) (k : ℕ) (τ : Fin k → α) (x : α) : Finset α :=
  (((runState e c t₁ m Q k τ).1) \
    Rset e c m (runState e c t₁ m Q k τ).1 (runState e c t₁ m Q k τ).2 k).filter (fun y => x ≤ y)
/-- Bad event of type 2. -/
def Bad2 (Q : Finset α) (k : ℕ) (τ : Fin k → α) (x : α) (F : Finset α) : Prop :=
  m ≤ (upSet e c t₁ m Q k τ x).card ∧ Disjoint (upSet e c t₁ m Q k τ x) F

end Scan

section Lemmas
variable {e : α → ℕ} {c : α → ℕ → ℝ} {t₁ : ℕ} {Bc : ℝ} {m : ℕ}
lemma sum_ite_split (j : α) (g : ℕ → α) {a E b : ℕ} (haE : a ≤ E) (hEb : E ≤ b) :
    ∑ u ∈ Ico a b, c (if u < E then j else g u) u =
      segLoss c j a E + ∑ u ∈ Ico E b, c (g u) u := by
  rw [← sum_Ico_consecutive _ haE hEb]
  congr 1
  · unfold segLoss
    apply sum_congr rfl
    intro u hu
    rw [mem_Ico] at hu
    simp [hu.2]
  · apply sum_congr rfl
    intro u hu
    rw [mem_Ico] at hu
    simp [not_lt.mpr hu.1]
/-- Case 1: an element of the working set with a sampled earlier comparable expert is covered. -/
lemma covered_of_chain (hmono : Monotone e) (F W : Finset α) (E k : ℕ) (hE1 : E ≤ t₁)
    (hEF : E = t₁ ∨ ∃ f ∈ F, e f = E)
    (g : ℕ → α) (hg : ∀ u ∈ Ico E t₁, g u ∈ F ∧ g u ∉ W ∧ e (g u) ≤ u)
    (hsw : ∀ u, E ≤ u → u + 1 < t₁ → g (u + 1) ≠ g u → ∃ f ∈ F, e f = u + 1)
    (hchain : ∀ i ∈ W, (∑ u ∈ Ico E t₁, c (g u) u) + (2 ^ k - 1) ≤ segLoss c i E t₁)
    (i : α) (hi : i ∈ W) (hiE : e i ≤ E) (j : α) (hj : j ∈ Dset e c W E k i) (hjF : j ∈ F) :
    Covered e c t₁ F i := by
  unfold Dset at hj
  rw [mem_filter] at hj
  obtain ⟨-, hji, hjl⟩ := hj
  refine ⟨fun u => if u < E then j else g u, ⟨?_, ?_⟩, ?_⟩
  · intro u hu
    rw [mem_Ico] at hu
    by_cases huE : u < E
    · simp only [huE, ite_true]
      exact ⟨hjF, ne_of_lt hji, le_trans (hmono hji.le) hu.1⟩
    · simp only [huE, ite_false]
      obtain ⟨h1, h2, h3⟩ := hg u (mem_Ico.mpr ⟨not_lt.mp huE, hu.2⟩)
      exact ⟨h1, fun h => h2 (h ▸ hi), h3⟩
  · intro u hu hut hne
    by_cases h1 : u + 1 < E
    · simp [h1, show u < E by omega] at hne
    · by_cases h2 : u < E
      · have hE : E = u + 1 := by omega
        rcases hEF with hEt | hf
        · omega
        · obtain ⟨f, hf, hfe⟩ := hf
          exact ⟨f, hf, hfe.trans hE⟩
      · simp only [h1, h2, ite_false] at hne
        exact hsw u (by omega) hut hne
  · rw [sum_ite_split j g hiE hE1]
    have hsplit := segLoss_split c i hiE hE1
    have hc := hchain i hi
    have h2k : (0 : ℝ) ≤ 2 ^ k := by positivity
    linarith
/-- Membership in the next working set. -/
lemma mem_nextW {W : Finset α} {E k : ℕ} {j i : α} :
    i ∈ nextW e c m W E k j ↔
      i ∈ W ∧ i ∉ Rset e c m W E k ∧ ¬ (e j ≤ e i ∧ i ≠ j) ∧ i ≠ j ∧ i ∉ Dset e c W E k j := by
  unfold nextW Oset
  simp only [mem_sdiff, mem_erase, mem_filter]
  tauto
/-- The inductive step: following a sampled pivot `j` preserves the chain invariant. -/
lemma inv_step (hmono : Monotone e) (F W : Finset α) (E k : ℕ) (hE1 : E ≤ t₁)
    (hEF : E = t₁ ∨ ∃ f ∈ F, e f = E)
    (hWE : ∀ i ∈ W, e i < E)
    (g : ℕ → α) (hg : ∀ u ∈ Ico E t₁, g u ∈ F ∧ g u ∉ W ∧ e (g u) ≤ u)
    (hsw : ∀ u, E ≤ u → u + 1 < t₁ → g (u + 1) ≠ g u → ∃ f ∈ F, e f = u + 1)
    (hchain : ∀ i ∈ W, (∑ u ∈ Ico E t₁, c (g u) u) + (2 ^ k - 1) ≤ segLoss c i E t₁)
    (j : α) (hjW : j ∈ W) (hjF : j ∈ F) :
    (∀ i ∈ nextW e c m W E k j, e i < e j) ∧ e j ≤ t₁ ∧
      ∃ g' : ℕ → α, (∀ u ∈ Ico (e j) t₁, g' u ∈ F ∧ g' u ∉ nextW e c m W E k j ∧ e (g' u) ≤ u) ∧
        (∀ u, e j ≤ u → u + 1 < t₁ → g' (u + 1) ≠ g' u → ∃ f ∈ F, e f = u + 1) ∧
        ∀ i ∈ nextW e c m W E k j,
          (∑ u ∈ Ico (e j) t₁, c (g' u) u) + (2 ^ (k + 1) - 1) ≤ segLoss c i (e j) t₁ := by
  have hjE : e j < E := hWE j hjW
  have hlt : ∀ i ∈ nextW e c m W E k j, e i < e j := by
    intro i hi
    rw [mem_nextW] at hi
    obtain ⟨-, -, hO, hij, -⟩ := hi
    by_contra h
    exact hO ⟨not_lt.mp h, hij⟩
  refine ⟨hlt, by omega, fun u => if u < E then j else g u, ?_, ?_, ?_⟩
  · intro u hu
    rw [mem_Ico] at hu
    by_cases huE : u < E
    · simp only [huE, ite_true]
      refine ⟨hjF, fun h => ?_, hu.1⟩
      rw [mem_nextW] at h
      exact h.2.2.2.1 rfl
    · simp only [huE, ite_false]
      obtain ⟨h1, h2, h3⟩ := hg u (mem_Ico.mpr ⟨not_lt.mp huE, hu.2⟩)
      exact ⟨h1, fun h => h2 (mem_nextW.mp h).1, h3⟩
  · intro u hu hut hne
    by_cases h1 : u + 1 < E
    · simp [h1, show u < E by omega] at hne
    · by_cases h2 : u < E
      · have hE : E = u + 1 := by omega
        rcases hEF with hEt | hf
        · omega
        · obtain ⟨f, hf, hfe⟩ := hf
          exact ⟨f, hf, hfe.trans hE⟩
      · simp only [h1, h2, ite_false] at hne
        exact hsw u (by omega) hut hne
  · intro i hi
    have hie := hlt i hi
    have hi' := mem_nextW.mp hi
    obtain ⟨hiW, -, -, hij, hiD⟩ := hi'
    have hij' : i < j := by
      by_contra h
      exact absurd (hmono (not_lt.mp h)) (not_le.mpr hie)
    have hD : segLoss c j (e j) E < segLoss c i (e j) E - 2 ^ k := by
      by_contra h
      apply hiD
      unfold Dset
      rw [mem_filter]
      exact ⟨hiW, hij', by linarith⟩
    rw [sum_ite_split j g hjE.le hE1]
    have hsplit := segLoss_split c i hjE.le hE1
    have hc := hchain i hiW
    have : (2 : ℝ) ^ (k + 1) = 2 * 2 ^ k := by ring
    linarith
lemma card_nextW_ge (W : Finset α) (E k : ℕ) (j : α) :
    W.card ≤ (nextW e c m W E k j).card + (Rset e c m W E k).card + (Oset e c m W E k j).card + 1 +
      (Dset e c W E k j).card := by
  unfold nextW
  have h1 := card_le_card_sdiff_add_card (s := W) (t := Rset e c m W E k)
  have h2 := card_le_card_sdiff_add_card (s := W \ Rset e c m W E k) (t := Oset e c m W E k j)
  have h3 : ((W \ Rset e c m W E k) \ Oset e c m W E k j).card ≤
      (((W \ Rset e c m W E k) \ Oset e c m W E k j).erase j).card + 1 := by
    have := pred_card_le_card_erase (s := (W \ Rset e c m W E k) \ Oset e c m W E k j) (a := j)
    omega
  have h4 := card_le_card_sdiff_add_card
    (s := ((W \ Rset e c m W E k) \ Oset e c m W E k j).erase j) (t := Dset e c W E k j)
  omega
lemma Rset_subset (W : Finset α) (E k : ℕ) : Rset e c m W E k ⊆ W := filter_subset _ _
lemma card_Dset_lt_of_not_mem_R {W : Finset α} {E k : ℕ} {j : α} (hjW : j ∈ W)
    (hjR : j ∉ Rset e c m W E k) : (Dset e c W E k j).card < m := by
  unfold Rset at hjR
  rw [mem_filter] at hjR
  push_neg at hjR
  exact hjR hjW
/-- Later-or-tied elements are few if few lie strictly above the pivot. -/
lemma card_Oset_le (hmono : Monotone e) (Q W : Finset α) (hWQ : W ⊆ Q) (E k : ℕ) (j : α) :
    (Oset e c m W E k j).card ≤
      ((W \ Rset e c m W E k).filter (fun y => j < y)).card + (Q.filter (fun y => e y = e j)).card := by
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro y hy
  unfold Oset at hy
  rw [mem_filter] at hy
  obtain ⟨hyWR, hjy, hyj⟩ := hy
  rw [mem_union, mem_filter, mem_filter]
  rcases lt_or_gt_of_ne hyj with h | h
  · right
    exact ⟨hWQ (mem_sdiff.mp hyWR).1, le_antisymm (hmono h.le) hjy⟩
  · left
    exact ⟨hyWR, h⟩
/-- At the last scale, every earlier element is comparable, so all but `m` elements are in `R`. -/
lemma card_sdiff_Rset_le_of_large (hc0 : ∀ i u, 0 ≤ c i u) (hcB : ∀ i u, c i u ≤ Bc) (hBc : 0 ≤ Bc)
    (W : Finset α) (E k : ℕ) (hEt : E ≤ t₁) (hΛ : Bc * t₁ ≤ 2 ^ k) :
    (W \ Rset e c m W E k).card ≤ m := by
  -- Dset is all earlier elements
  have hD : ∀ i, Dset e c W E k i = W.filter (fun j => j < i) := by
    intro i
    unfold Dset
    apply filter_congr
    intro j _
    constructor
    · exact fun h => h.1
    · intro h
      refine ⟨h, ?_⟩
      have h1 : segLoss c j (e i) E ≤ Bc * t₁ := by
        unfold segLoss
        calc ∑ u ∈ Ico (e i) E, c j u ≤ ∑ _u ∈ Ico (e i) E, Bc := sum_le_sum fun u _ => hcB j u
          _ = Bc * (E - e i : ℕ) := by rw [sum_const, Nat.card_Ico, nsmul_eq_mul, mul_comm]
          _ ≤ Bc * t₁ := by
            apply mul_le_mul_of_nonneg_left _ hBc
            exact_mod_cast (Nat.sub_le E (e i)).trans hEt
      have h2 : 0 ≤ segLoss c i (e i) E := sum_nonneg fun u _ => hc0 i u
      linarith
  -- the map i ↦ #(earlier elements of W) is injective on W and < m on W \ R
  rw [← card_range m]
  apply card_le_card_of_injOn (fun i => (W.filter (fun j => j < i)).card)
  · intro i hi
    rw [mem_coe, mem_sdiff] at hi
    have := hi.2
    unfold Rset at this
    rw [mem_filter, hD i] at this
    push_neg at this
    simpa using this hi.1
  · intro i hi i' hi' h
    simp only at h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have : (W.filter (fun j => j < i)).card < (W.filter (fun j => j < i')).card := by
        apply card_lt_card
        refine ⟨fun x hx => ?_, fun hsub => ?_⟩
        · rw [mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.trans hlt⟩
        · have := hsub (mem_filter.mpr ⟨(mem_sdiff.mp hi).1, hlt⟩)
          rw [mem_filter] at this
          exact lt_irrefl _ this.2
      omega
    · have : (W.filter (fun j => j < i')).card < (W.filter (fun j => j < i)).card := by
        apply card_lt_card
        refine ⟨fun x hx => ?_, fun hsub => ?_⟩
        · rw [mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.trans hlt⟩
        · have := hsub (mem_filter.mpr ⟨(mem_sdiff.mp hi').1, hlt⟩)
          rw [mem_filter] at this
          exact lt_irrefl _ this.2
      omega

end Lemmas

section Main
variable {e : α → ℕ} {c : α → ℕ → ℝ} {t₁ : ℕ} {Bc : ℝ} {m : ℕ}
/-- The chain invariant after `k` pivots. -/
def Inv (Q F : Finset α) (K m₃ k : ℕ) (W : Finset α) (E : ℕ) : Prop :=
  W ⊆ Q ∧ E ≤ t₁ ∧ (E = t₁ ∨ ∃ f ∈ F, e f = E) ∧ (∀ i ∈ W, e i < E) ∧
    (∃ g : ℕ → α, (∀ u ∈ Ico E t₁, g u ∈ F ∧ g u ∉ W ∧ e (g u) ≤ u) ∧
      (∀ u, E ≤ u → u + 1 < t₁ → g (u + 1) ≠ g u → ∃ f ∈ F, e f = u + 1) ∧
      ∀ i ∈ W, (∑ u ∈ Ico E t₁, c (g u) u) + (2 ^ k - 1) ≤ segLoss c i E t₁) ∧
    (Q.card : ℝ) - k * ((Q.card : ℝ) / (4 * K) + 2 * m + m₃ + 1) ≤ W.card
/-- The success conclusion. -/
def Success (Q F : Finset α) (K : ℕ) : Prop :=
  (Q.card : ℝ) / (4 * K) ≤
    ((Q.filter (fun i => i ∉ F ∧ Covered e c t₁ F i)).card : ℝ) + F.card
lemma success_of_bigR (hmono : Monotone e) (Q F : Finset α) (K m₃ k : ℕ) (τ : Fin k → α)
    (hinv : Inv (e := e) (c := c) (t₁ := t₁) (m := m) Q F K m₃ k
      (runState e c t₁ m Q k τ).1 (runState e c t₁ m Q k τ).2)
    (h1 : ∀ i ∈ Q, ¬ Bad1 e c t₁ m Q k τ i F)
    (hR : (Q.card : ℝ) / (4 * K) ≤
      (Rset e c m (runState e c t₁ m Q k τ).1 (runState e c t₁ m Q k τ).2 k).card) :
    Success (e := e) (c := c) (t₁ := t₁) Q F K := by
  set W := (runState e c t₁ m Q k τ).1 with hWdef
  set E := (runState e c t₁ m Q k τ).2 with hEdef
  obtain ⟨hWQ, hEt, hEF, hWE, ⟨g, hg, hsw, hchain⟩, -⟩ := hinv
  set R := Rset e c m W E k
  have hsub : R \ F ⊆ Q.filter (fun i => i ∉ F ∧ Covered e c t₁ F i) := by
    intro i hi
    rw [mem_sdiff] at hi
    have hiW : i ∈ W := Rset_subset W E k hi.1
    have hmD : m ≤ (Dset e c W E k i).card := (mem_filter.mp hi.1).2
    have hnd : ¬ Disjoint (Dset e c W E k i) F := fun hd => h1 i (hWQ hiW) ⟨hiW, hmD, hd⟩
    obtain ⟨j, hjD, hjF⟩ := not_disjoint_iff.mp hnd
    rw [mem_filter]
    exact ⟨hWQ hiW, hi.2, covered_of_chain hmono F W E k hEt hEF g hg hsw hchain i hiW (hWE i hiW).le j hjD hjF⟩
  have h3 := card_le_card hsub
  have h4 := card_le_card_sdiff_add_card (s := R) (t := F)
  unfold Success
  have : (R.card : ℝ) ≤ ((Q.filter (fun i => i ∉ F ∧ Covered e c t₁ F i)).card : ℝ) + F.card := by
    exact_mod_cast h4.trans (Nat.add_le_add_right h3 _)
  linarith
lemma runState_snoc (Q : Finset α) (k : ℕ) (τ : Fin k → α) (j : α) :
    runState e c t₁ m Q (k + 1) (Fin.snoc τ j) =
      (nextW e c m (runState e c t₁ m Q k τ).1 (runState e c t₁ m Q k τ).2 k j, e j) := by
  simp [runState, Fin.init_snoc, Fin.snoc_last]
lemma upSet_eq (Q : Finset α) (k : ℕ) (τ : Fin k → α) (x : α) :
    upSet e c t₁ m Q k τ x = ((runState e c t₁ m Q k τ).1 \
      Rset e c m (runState e c t₁ m Q k τ).1 (runState e c t₁ m Q k τ).2 k).filter (fun y => x ≤ y) :=
  rfl
/-- The step of the scan: pick the pivot and re-establish the invariant. -/
lemma step_inv (hmono : Monotone e) (hm : 1 ≤ m) (Q F : Finset α) (K m₃ k : ℕ) (hk : k + 1 < K)
    (hties : ∀ y ∈ Q, (Q.filter (fun x => e x = e y)).card ≤ m₃)
    (hM : 4 * K * (2 * m + m₃ + 1) ≤ Q.card)
    (τ : Fin k → α) (hτ : ∀ l, τ l ∈ Q)
    (hinv : Inv (e := e) (c := c) (t₁ := t₁) (m := m) Q F K m₃ k
      (runState e c t₁ m Q k τ).1 (runState e c t₁ m Q k τ).2)
    (h2 : ∀ x ∈ Q, ¬ Bad2 e c t₁ m Q k τ x F)
    (hR : ((Rset e c m (runState e c t₁ m Q k τ).1 (runState e c t₁ m Q k τ).2 k).card : ℝ) <
      (Q.card : ℝ) / (4 * K)) :
    ∃ τ' : Fin (k + 1) → α, (∀ l, τ' l ∈ Q) ∧
      Inv (e := e) (c := c) (t₁ := t₁) (m := m) Q F K m₃ (k + 1)
        (runState e c t₁ m Q (k + 1) τ').1 (runState e c t₁ m Q (k + 1) τ').2 := by
  set W := (runState e c t₁ m Q k τ).1 with hWdef
  set E := (runState e c t₁ m Q k τ).2 with hEdef
  obtain ⟨hWQ, hEt, hEF, hWE, ⟨g, hg, hsw, hchain⟩, hsize⟩ := hinv
  set R := Rset e c m W E k with hRdef
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hMr : (4 * K * (2 * m + m₃ + 1) : ℝ) ≤ Q.card := by exact_mod_cast hM
  -- size of W \ R
  have hWR : (m : ℝ) ≤ ((W \ R).card : ℝ) := by
    have hc : ((W \ R).card : ℝ) = W.card - R.card := by
      rw [card_sdiff_of_subset (Rset_subset W E k)]
      push_cast [card_le_card (Rset_subset W E k)]
      ring
    have hk' : (k : ℝ) ≤ K := by exact_mod_cast (show k ≤ K by omega)
    have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
    have h4K : (Q.card : ℝ) / (4 * K) ≤ Q.card / 4 := by
      apply div_le_div_of_nonneg_left (by positivity) (by norm_num)
      linarith
    have hq : (k : ℝ) * ((Q.card : ℝ) / (4 * K) + 2 * m + m₃ + 1) ≤ Q.card / 4 + Q.card / 4 := by
      have : (k : ℝ) * ((Q.card : ℝ) / (4 * K)) ≤ Q.card / 4 := by
        rw [mul_div_assoc']
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have : (0 : ℝ) ≤ Q.card := by positivity
        nlinarith
      have : (k : ℝ) * (2 * m + m₃ + 1) ≤ Q.card / 4 := by
        have : (0 : ℝ) ≤ 2 * m + m₃ + 1 := by positivity
        nlinarith
      nlinarith
    rw [hc]
    have : (m : ℝ) * 8 ≤ Q.card := by
      have : (1 : ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
      have : (0 : ℝ) ≤ m₃ + 1 := by positivity
      nlinarith
    linarith
  have hmpos : 0 < m := hm
  have hWRm : m ≤ (W \ R).card := by exact_mod_cast hWR
  have hWRne : (W \ R).Nonempty := card_pos.mp (by omega)
  -- (W \ R) meets F
  have hmeet : ((W \ R).filter (fun y => y ∈ F)).Nonempty := by
    by_contra hne
    apply h2 ((W \ R).min' hWRne) (hWQ (mem_sdiff.mp (min'_mem _ hWRne)).1)
    have hup : upSet e c t₁ m Q k τ ((W \ R).min' hWRne) = W \ R := by
      rw [upSet_eq]
      apply filter_true_of_mem
      intro y hy
      exact min'_le _ _ hy
    unfold Bad2
    rw [hup]
    refine ⟨hWRm, ?_⟩
    rw [disjoint_left]
    intro y hy hyF
    exact hne ⟨y, mem_filter.mpr ⟨hy, hyF⟩⟩
  set j := ((W \ R).filter (fun y => y ∈ F)).max' hmeet with hjdef
  have hjmem := mem_filter.mp (max'_mem _ hmeet)
  have hjWR : j ∈ W \ R := hjmem.1
  have hjF : j ∈ F := hjmem.2
  have hjW : j ∈ W := (mem_sdiff.mp hjWR).1
  have hjR : j ∉ R := (mem_sdiff.mp hjWR).2
  have hjmax : ∀ y ∈ W \ R, y ∈ F → y ≤ j := fun y hy hyF =>
    le_max' _ y (mem_filter.mpr ⟨hy, hyF⟩)
  -- few elements above j
  have habove : ((W \ R).filter (fun y => j < y)).card < m := by
    by_contra hge
    push_neg at hge
    have hXne : ((W \ R).filter (fun y => j < y)).Nonempty := by
      rw [← card_pos]; omega
    set x := ((W \ R).filter (fun y => j < y)).min' hXne
    have hx := mem_filter.mp (min'_mem _ hXne)
    apply h2 x (hWQ (mem_sdiff.mp hx.1).1)
    have hup : upSet e c t₁ m Q k τ x = (W \ R).filter (fun y => j < y) := by
      rw [upSet_eq]
      ext y
      simp only [mem_filter]
      constructor
      · rintro ⟨hy, hxy⟩; exact ⟨hy, lt_of_lt_of_le hx.2 hxy⟩
      · rintro ⟨hy, hjy⟩; exact ⟨hy, min'_le _ _ (mem_filter.mpr ⟨hy, hjy⟩)⟩
    unfold Bad2
    rw [hup]
    refine ⟨hge, ?_⟩
    rw [disjoint_left]
    intro y hy hyF
    have := hjmax y (mem_filter.mp hy).1 hyF
    exact absurd (mem_filter.mp hy).2 (not_lt.mpr this)
  -- the new invariant
  obtain ⟨hlt, hjt, g', hg', hsw', hchain'⟩ :=
    inv_step (m := m) hmono F W E k hEt hEF hWE g hg hsw hchain j hjW hjF
  refine ⟨Fin.snoc τ j, ?_, ?_⟩
  · intro l
    refine Fin.lastCases ?_ (fun l => ?_) l
    · simp [hWQ hjW]
    · simp [hτ l]
  rw [runState_snoc]
  refine ⟨fun i hi => hWQ (mem_nextW.mp hi).1, hjt, Or.inr ⟨j, hjF, rfl⟩, hlt, ⟨g', hg', hsw', hchain'⟩, ?_⟩
  -- size
  have hcard := card_nextW_ge (e := e) (c := c) (m := m) W E k j
  have hO := card_Oset_le (c := c) (m := m) hmono Q W hWQ E k j
  rw [← hRdef] at hO
  rw [← hRdef] at hcard
  have hties' := hties j (hWQ hjW)
  have hD := card_Dset_lt_of_not_mem_R hjW hjR
  have hsum : (W.card : ℝ) ≤ (nextW e c m W E k j).card + R.card + (m - 1 + m₃) + 1 + (m - 1) := by
    have : W.card + 2 ≤ (nextW e c m W E k j).card + R.card + (m + m₃) + 1 + m := by omega
    have h' : (W.card : ℝ) + 2 ≤ (nextW e c m W E k j).card + R.card + (m + m₃) + 1 + m := by
      exact_mod_cast this
    linarith
  push_cast
  nlinarith
/-- **Deterministic shrink lemma.** If no bad event occurs, at least `|Q|/(4K) − |F|` unsampled
experts are covered by `F`. -/
theorem shrink_det (hmono : Monotone e) (hc0 : ∀ i u, 0 ≤ c i u) (hcB : ∀ i u, c i u ≤ Bc)
    (hBc : 0 ≤ Bc) (hm : 1 ≤ m) (Q F : Finset α) (K m₃ : ℕ) (hK : 1 ≤ K)
    (hQ : ∀ i ∈ Q, e i < t₁) (hΛ : Bc * t₁ ≤ 2 ^ (K - 1))
    (hties : ∀ y ∈ Q, (Q.filter (fun x => e x = e y)).card ≤ m₃)
    (hM : 4 * K * (2 * m + m₃ + 1) ≤ Q.card)
    (h1 : ∀ k < K, ∀ τ : Fin k → α, (∀ l, τ l ∈ Q) → ∀ i ∈ Q, ¬ Bad1 e c t₁ m Q k τ i F)
    (h2 : ∀ k < K, ∀ τ : Fin k → α, (∀ l, τ l ∈ Q) → ∀ x ∈ Q, ¬ Bad2 e c t₁ m Q k τ x F) :
    Success (e := e) (c := c) (t₁ := t₁) Q F K := by
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  -- the induction
  have key : ∀ k, k < K → Success (e := e) (c := c) (t₁ := t₁) Q F K ∨
      ∃ τ : Fin k → α, (∀ l, τ l ∈ Q) ∧
        Inv (e := e) (c := c) (t₁ := t₁) (m := m) Q F K m₃ k
          (runState e c t₁ m Q k τ).1 (runState e c t₁ m Q k τ).2 := by
    intro k
    induction k with
    | zero =>
      intro _
      right
      refine ⟨Fin.elim0, fun l => l.elim0, ?_⟩
      have hQne : Q.Nonempty := card_pos.mp (by nlinarith)
      refine ⟨subset_refl _, le_refl _, Or.inl rfl, hQ, ⟨fun _ => hQne.choose, ?_, ?_, ?_⟩, ?_⟩
      · intro u hu; simp [runState] at hu
      · intro u hu hut _; simp [runState] at hu; omega
      · intro i _; simp [runState, segLoss]
      · simp [runState]
    | succ k ih =>
      intro hk
      rcases ih (by omega) with hs | ⟨τ, hτ, hinv⟩
      · exact Or.inl hs
      by_cases hR : (Q.card : ℝ) / (4 * K) ≤
          (Rset e c m (runState e c t₁ m Q k τ).1 (runState e c t₁ m Q k τ).2 k).card
      · exact Or.inl (success_of_bigR hmono Q F K m₃ k τ hinv (h1 k (by omega) τ hτ) hR)
      · right
        exact step_inv hmono hm Q F K m₃ k hk hties hM τ hτ hinv (h2 k (by omega) τ hτ)
          (lt_of_not_ge hR)
  rcases key (K - 1) (by omega) with hs | ⟨τ, hτ, hinv⟩
  · exact hs
  apply success_of_bigR hmono Q F K m₃ (K - 1) τ hinv (h1 (K - 1) (by omega) τ hτ)
  obtain ⟨hWQ, hEt, -, -, -, hsize⟩ := hinv
  set W := (runState e c t₁ m Q (K - 1) τ).1
  set E := (runState e c t₁ m Q (K - 1) τ).2
  have hsd := card_sdiff_Rset_le_of_large (e := e) (m := m) hc0 hcB hBc W E (K - 1) hEt hΛ
  have hsub := Rset_subset (e := e) (c := c) (m := m) W E (K - 1)
  have hc : ((W \ Rset e c m W E (K - 1)).card : ℝ) = W.card - (Rset e c m W E (K - 1)).card := by
    rw [card_sdiff_of_subset hsub]
    push_cast [card_le_card hsub]
    ring
  have hsd' : ((W \ Rset e c m W E (K - 1)).card : ℝ) ≤ m := by exact_mod_cast hsd
  have hMr : (4 * K * (2 * m + m₃ + 1) : ℝ) ≤ Q.card := by exact_mod_cast hM
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hkK : ((K - 1 : ℕ) : ℝ) ≤ K := by exact_mod_cast Nat.sub_le K 1
  have hQ0 : (0 : ℝ) ≤ Q.card := by positivity
  have h4K : (Q.card : ℝ) / (4 * K) ≤ Q.card / 4 := by
    apply div_le_div_of_nonneg_left hQ0 (by norm_num); linarith
  have hq1 : ((K - 1 : ℕ) : ℝ) * ((Q.card : ℝ) / (4 * K)) ≤ Q.card / 4 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hq2 : ((K - 1 : ℕ) : ℝ) * (2 * m + m₃ + 1) ≤ Q.card / 4 := by
    have : (0 : ℝ) ≤ 2 * m + m₃ + 1 := by positivity
    nlinarith
  have hm8 : (m : ℝ) * 8 ≤ Q.card := by
    have : (0 : ℝ) ≤ m₃ + 1 := by positivity
    nlinarith
  nlinarith

end Main

section Prob
/-- Weight of the subset `F ⊆ Q` when each element is kept independently with probability `p`. -/
noncomputable def wt (p : ℝ) (Q F : Finset α) : ℝ := p ^ F.card * (1 - p) ^ (Q.card - F.card)
/-- Probability of an event about the random subset `F ⊆ Q`. -/
noncomputable def pr (p : ℝ) (Q : Finset α) (P : Finset α → Prop) : ℝ :=
  ∑ F ∈ Q.powerset, wt p Q F * (if P F then 1 else 0)
variable {p : ℝ}
lemma wt_nonneg (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (Q F : Finset α) : 0 ≤ wt p Q F :=
  mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (by linarith) _)
lemma sum_wt (Q : Finset α) : ∑ F ∈ Q.powerset, wt p Q F = 1 := by
  unfold wt
  rw [sum_pow_mul_eq_add_pow]
  simp
lemma pr_nonneg (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (Q : Finset α) (P : Finset α → Prop) : 0 ≤ pr p Q P :=
  sum_nonneg fun F _ => mul_nonneg (wt_nonneg hp0 hp1 Q F) (by split_ifs <;> norm_num)
lemma pr_mono (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (Q : Finset α) {P P' : Finset α → Prop}
    (h : ∀ F ⊆ Q, P F → P' F) : pr p Q P ≤ pr p Q P' := by
  apply sum_le_sum
  intro F hF
  apply mul_le_mul_of_nonneg_left _ (wt_nonneg hp0 hp1 Q F)
  have := h F (mem_powerset.mp hF)
  split_ifs <;> simp_all
/-- Union bound. -/
lemma pr_exists_le (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {β : Type*} (Q : Finset α) (S : Finset β)
    (P : β → Finset α → Prop) :
    pr p Q (fun F => ∃ b ∈ S, P b F) ≤ ∑ b ∈ S, pr p Q (P b) := by
  unfold pr
  rw [sum_comm]
  apply sum_le_sum
  intro F _
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (wt_nonneg hp0 hp1 Q F)
  split_ifs with h
  · obtain ⟨b, hb, hP⟩ := h
    calc (1 : ℝ) = if P b F then 1 else 0 := by simp [hP]
      _ ≤ ∑ b ∈ S, if P b F then 1 else 0 :=
          single_le_sum (f := fun b => if P b F then (1:ℝ) else 0)
            (fun b _ => by split_ifs <;> norm_num) hb
  · exact sum_nonneg fun b _ => by split_ifs <;> norm_num
lemma pr_eq_filter (Q : Finset α) (P : Finset α → Prop) :
    pr p Q P = ∑ F ∈ Q.powerset.filter P, wt p Q F := by
  unfold pr
  simp only [mul_ite, mul_one, mul_zero]
  rw [sum_filter]
/-- A fixed subset `A ⊆ Q` is missed entirely with probability `(1-p)^|A|`. -/
lemma pr_disjoint (A Q : Finset α) (hAQ : A ⊆ Q) :
    pr p Q (fun F => Disjoint A F) = (1 - p) ^ A.card := by
  rw [pr_eq_filter]
  calc _ = ∑ F ∈ (Q \ A).powerset, wt p Q F := by
        apply sum_congr _ (fun _ _ => rfl)
        ext F
        simp only [mem_filter, mem_powerset]
        constructor
        · rintro ⟨hFQ, hd⟩
          intro x hx
          rw [mem_sdiff]
          exact ⟨hFQ hx, fun hxA => disjoint_left.mp hd hxA hx⟩
        · intro hF
          refine ⟨hF.trans sdiff_subset, ?_⟩
          rw [disjoint_right]
          intro x hx hxA
          exact (mem_sdiff.mp (hF hx)).2 hxA
      _ = (1 - p) ^ A.card := by
          have hcard : Q.card = (Q \ A).card + A.card := by
            rw [card_sdiff_of_subset hAQ]; have := card_le_card hAQ; omega
          have : ∀ F ∈ (Q \ A).powerset, wt p Q F =
              (1 - p) ^ A.card * (p ^ F.card * (1 - p) ^ ((Q \ A).card - F.card)) := by
            intro F hF
            have hle := card_le_card (mem_powerset.mp hF)
            unfold wt
            rw [hcard, show (Q \ A).card + A.card - F.card = A.card + ((Q \ A).card - F.card) by omega,
              pow_add]
            ring
          rw [sum_congr rfl this, ← mul_sum, sum_pow_mul_eq_add_pow]
          simp
/-- Chernoff-type bound on the size of the sample. -/
lemma pr_card_ge (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (Q : Finset α) (a : ℝ) :
    pr p Q (fun F => a ≤ F.card) ≤ Real.exp (-a) * (1 + (Real.exp 1 - 1) * p) ^ Q.card := by
  unfold pr
  calc ∑ F ∈ Q.powerset, wt p Q F * (if a ≤ F.card then 1 else 0)
      ≤ ∑ F ∈ Q.powerset, wt p Q F * Real.exp (F.card - a) := by
        apply sum_le_sum
        intro F _
        apply mul_le_mul_of_nonneg_left _ (wt_nonneg hp0 hp1 Q F)
        split_ifs with h
        · rw [Real.one_le_exp_iff]; linarith
        · exact (Real.exp_pos _).le
    _ = Real.exp (-a) * ∑ F ∈ Q.powerset, (p * Real.exp 1) ^ F.card * (1 - p) ^ (Q.card - F.card) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro F _
        unfold wt
        have : Real.exp (F.card - a) = Real.exp 1 ^ F.card * Real.exp (-a) := by
          rw [← Real.exp_nat_mul, mul_one, ← Real.exp_add]; ring_nf
        rw [this, mul_pow]
        ring
    _ = Real.exp (-a) * (1 + (Real.exp 1 - 1) * p) ^ Q.card := by
        rw [sum_pow_mul_eq_add_pow]; ring_nf

end Prob

section ProbMain
variable {e : α → ℕ} {c : α → ℕ → ℝ} {t₁ : ℕ} {Bc : ℝ} {m : ℕ} {p : ℝ}
lemma nextW_subset (W : Finset α) (E k : ℕ) (j : α) : nextW e c m W E k j ⊆ W :=
  fun _ h => (mem_nextW.mp h).1
lemma runState_subset (Q : Finset α) : ∀ (k : ℕ) (τ : Fin k → α), (runState e c t₁ m Q k τ).1 ⊆ Q
  | 0, _ => subset_refl _
  | k + 1, τ => (nextW_subset _ _ _ _).trans (runState_subset Q k (Fin.init τ))
lemma pr_bad1_le (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (Q : Finset α) (k : ℕ) (τ : Fin k → α) (i : α) :
    pr p Q (Bad1 e c t₁ m Q k τ i) ≤ (1 - p) ^ m := by
  set W := (runState e c t₁ m Q k τ).1
  set E := (runState e c t₁ m Q k τ).2
  set D := Dset e c W E k i
  by_cases h : i ∈ W ∧ m ≤ D.card
  · calc pr p Q (Bad1 e c t₁ m Q k τ i) ≤ pr p Q (fun F => Disjoint D F) :=
          pr_mono hp0 hp1 Q (fun F _ hF => hF.2.2)
      _ = (1 - p) ^ D.card :=
          pr_disjoint D Q ((filter_subset _ _).trans (runState_subset Q k τ))
      _ ≤ (1 - p) ^ m := pow_le_pow_of_le_one (by linarith) (by linarith) h.2
  · calc pr p Q (Bad1 e c t₁ m Q k τ i) ≤ pr p Q (fun _ => False) :=
          pr_mono hp0 hp1 Q (fun F _ hF => h ⟨hF.1, hF.2.1⟩)
      _ = 0 := by simp [pr]
      _ ≤ (1 - p) ^ m := pow_nonneg (by linarith) _
lemma pr_bad2_le (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (Q : Finset α) (k : ℕ) (τ : Fin k → α) (x : α) :
    pr p Q (Bad2 e c t₁ m Q k τ x) ≤ (1 - p) ^ m := by
  set A := upSet e c t₁ m Q k τ x
  by_cases h : m ≤ A.card
  · calc pr p Q (Bad2 e c t₁ m Q k τ x) ≤ pr p Q (fun F => Disjoint A F) :=
          pr_mono hp0 hp1 Q (fun F _ hF => hF.2)
      _ = (1 - p) ^ A.card := by
          apply pr_disjoint A Q
          exact (filter_subset _ _).trans (sdiff_subset.trans (runState_subset Q k τ))
      _ ≤ (1 - p) ^ m := pow_le_pow_of_le_one (by linarith) (by linarith) h
  · calc pr p Q (Bad2 e c t₁ m Q k τ x) ≤ pr p Q (fun _ => False) :=
          pr_mono hp0 hp1 Q (fun F _ hF => h hF.1)
      _ = 0 := by simp [pr]
      _ ≤ (1 - p) ^ m := pow_nonneg (by linarith) _
/-- **Probabilistic shrink lemma.** With a random filter (each expert kept w.p. `p`), the success
conclusion fails with probability at most `2 K |Q|^(K+1) (1-p)^m`. -/
theorem shrink_prob (hmono : Monotone e) (hc0 : ∀ i u, 0 ≤ c i u) (hcB : ∀ i u, c i u ≤ Bc)
    (hBc : 0 ≤ Bc) (hm : 1 ≤ m) (Q : Finset α) (K m₃ : ℕ) (hK : 1 ≤ K)
    (hQ : ∀ i ∈ Q, e i < t₁) (hΛ : Bc * t₁ ≤ 2 ^ (K - 1))
    (hties : ∀ y ∈ Q, (Q.filter (fun x => e x = e y)).card ≤ m₃)
    (hM : 4 * K * (2 * m + m₃ + 1) ≤ Q.card) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    pr p Q (fun F => ¬ Success (e := e) (c := c) (t₁ := t₁) Q F K) ≤
      2 * K * (Q.card : ℝ) ^ (K + 1) * (1 - p) ^ m := by
  have hQ1 : 1 ≤ Q.card := by nlinarith
  calc pr p Q (fun F => ¬ Success (e := e) (c := c) (t₁ := t₁) Q F K)
      ≤ pr p Q (fun F => ∃ k ∈ range K, ∃ τ ∈ Fintype.piFinset (fun _ : Fin k => Q),
          (∃ i ∈ Q, Bad1 e c t₁ m Q k τ i F) ∨ (∃ x ∈ Q, Bad2 e c t₁ m Q k τ x F)) := by
        apply pr_mono hp0 hp1 Q
        intro F _ hF
        by_contra hno
        push_neg at hno
        apply hF
        apply shrink_det hmono hc0 hcB hBc hm Q F K m₃ hK hQ hΛ hties hM
        · intro k hk τ hτ i hi hb
          exact (hno k (mem_range.mpr hk) τ (Fintype.mem_piFinset.mpr hτ)).1 i hi hb
        · intro k hk τ hτ x hx hb
          exact (hno k (mem_range.mpr hk) τ (Fintype.mem_piFinset.mpr hτ)).2 x hx hb
    _ ≤ ∑ k ∈ range K, ∑ τ ∈ Fintype.piFinset (fun _ : Fin k => Q),
          (∑ i ∈ Q, pr p Q (Bad1 e c t₁ m Q k τ i) + ∑ x ∈ Q, pr p Q (Bad2 e c t₁ m Q k τ x)) := by
        refine (pr_exists_le hp0 hp1 Q _ _).trans (sum_le_sum fun k _ => ?_)
        refine (pr_exists_le hp0 hp1 Q _ _).trans (sum_le_sum fun τ _ => ?_)
        calc pr p Q (fun F => (∃ i ∈ Q, Bad1 e c t₁ m Q k τ i F) ∨ (∃ x ∈ Q, Bad2 e c t₁ m Q k τ x F))
            ≤ pr p Q (fun F => ∃ b ∈ (Q.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
                Q.map ⟨Sum.inr, Sum.inr_injective⟩),
                Sum.elim (fun i F => Bad1 e c t₁ m Q k τ i F) (fun x F => Bad2 e c t₁ m Q k τ x F) b F) := by
              apply pr_mono hp0 hp1 Q
              rintro F - (⟨i, hi, h⟩ | ⟨x, hx, h⟩)
              · exact ⟨Sum.inl i, mem_union_left _ (mem_map_of_mem _ hi), h⟩
              · exact ⟨Sum.inr x, mem_union_right _ (mem_map_of_mem _ hx), h⟩
          _ ≤ _ := pr_exists_le hp0 hp1 Q _ _
          _ ≤ _ := by
              rw [sum_union (by
                rw [disjoint_left]; intro b hb1 hb2
                obtain ⟨i, -, rfl⟩ := mem_map.mp hb1
                obtain ⟨x, -, hx⟩ := mem_map.mp hb2
                cases hx)]
              simp [sum_map]
    _ ≤ ∑ k ∈ range K, ∑ _τ ∈ Fintype.piFinset (fun _ : Fin k => Q),
          (∑ _i ∈ Q, (1 - p) ^ m + ∑ _x ∈ Q, (1 - p) ^ m) := by
        apply sum_le_sum; intro k _
        apply sum_le_sum; intro τ _
        exact add_le_add (sum_le_sum fun i _ => pr_bad1_le hp0 hp1 Q k τ i)
          (sum_le_sum fun x _ => pr_bad2_le hp0 hp1 Q k τ x)
    _ = ∑ k ∈ range K, (Q.card : ℝ) ^ k * (2 * Q.card * (1 - p) ^ m) := by
        apply sum_congr rfl; intro k _
        rw [sum_const, Fintype.card_piFinset]
        simp [prod_const, nsmul_eq_mul]
        ring
    _ ≤ ∑ _k ∈ range K, (Q.card : ℝ) ^ K * (2 * Q.card * (1 - p) ^ m) := by
        apply sum_le_sum; intro k hk
        apply mul_le_mul_of_nonneg_right _ (by have := pow_nonneg (show (0:ℝ) ≤ 1 - p by linarith) m; positivity)
        exact pow_le_pow_right₀ (by exact_mod_cast hQ1) (mem_range.mp hk).le
    _ = 2 * K * (Q.card : ℝ) ^ (K + 1) * (1 - p) ^ m := by
        rw [sum_const, card_range, nsmul_eq_mul]; ring
/-- The filtered pool for an arbitrary cover test `Cov`: the filter plus the experts it does not
cover. -/
noncomputable def filterSet (Cov : Finset α → α → Prop) (Q F : Finset α) : Finset α :=
  (F ∩ Q) ∪ Q.filter (fun i => i ∉ F ∧ ¬ Cov F i)
/-- **Shrink lemma, user form.** For any cover test implied by the true cover (e.g. a test on
estimated losses that passes whenever the true cover holds), the filtered pool has at most
`|Q| − |Q|/(4K) + a` experts, except with probability
`2 K |Q|^(K+1) (1-p)^m + e^{-a} (1 + (e-1) p)^|Q|`. -/
theorem filterSet_card_le_whp (Cov : Finset α → α → Prop)
    (hCov : ∀ F j, Covered e c t₁ F j → Cov F j)
    (hmono : Monotone e) (hc0 : ∀ i u, 0 ≤ c i u) (hcB : ∀ i u, c i u ≤ Bc)
    (hBc : 0 ≤ Bc) (hm : 1 ≤ m) (Q : Finset α) (K m₃ : ℕ) (hK : 1 ≤ K)
    (hQ : ∀ i ∈ Q, e i < t₁) (hΛ : Bc * t₁ ≤ 2 ^ (K - 1))
    (hties : ∀ y ∈ Q, (Q.filter (fun x => e x = e y)).card ≤ m₃)
    (hM : 4 * K * (2 * m + m₃ + 1) ≤ Q.card) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (a : ℝ) :
    pr p Q (fun F => (Q.card : ℝ) - Q.card / (4 * K) + a < (filterSet Cov Q F).card) ≤
      2 * K * (Q.card : ℝ) ^ (K + 1) * (1 - p) ^ m +
        Real.exp (-a) * (1 + (Real.exp 1 - 1) * p) ^ Q.card := by
  have hsplit : pr p Q (fun F => (Q.card : ℝ) - Q.card / (4 * K) + a < (filterSet Cov Q F).card) ≤
      pr p Q (fun F => ∃ b ∈ ({true, false} : Finset Bool),
        (if b then ¬ Success (e := e) (c := c) (t₁ := t₁) Q F K else a ≤ F.card)) := by
    apply pr_mono hp0 hp1 Q
    intro F hFQ hlt
    by_contra hno
    push_neg at hno
    have hS := hno true (by simp)
    have hF := hno false (by simp)
    simp only [ite_true, not_not] at hS
    simp only [Bool.false_eq_true, ite_false, not_le] at hF
    unfold Success at hS
    -- |filterSet| ≤ |F| + #(Q.filter ¬Covered ∧ ∉ F) = |F| + |Q \ F| − #cu
    have hsub : filterSet Cov Q F ⊆ F ∪ (Q.filter (fun i => i ∉ F ∧ ¬ Covered e c t₁ F i)) := by
      intro x hx
      unfold filterSet at hx
      rw [mem_union, mem_inter, mem_filter] at hx
      rw [mem_union, mem_filter]
      rcases hx with ⟨hxF, -⟩ | ⟨hxQ, hxF, hxC⟩
      · exact Or.inl hxF
      · exact Or.inr ⟨hxQ, hxF, fun h => hxC (hCov F x h)⟩
    have hpart : ((Q.filter (fun i => i ∉ F ∧ ¬ Covered e c t₁ F i)) ∪
        (Q.filter (fun i => i ∉ F ∧ Covered e c t₁ F i))).card + F.card ≤ Q.card := by
      rw [← card_union_of_disjoint]
      · exact card_le_card (by
          intro x; simp only [mem_union, mem_filter]
          intro h; rcases h with (h | h) | h
          · exact h.1
          · exact h.1
          · exact hFQ h)
      · rw [disjoint_left]; intro x h1 h2
        simp only [mem_union, mem_filter] at h1
        rcases h1 with h | h
        · exact h.2.1 h2
        · exact h.2.1 h2
    have hdisj := card_union_of_disjoint (s := Q.filter (fun i => i ∉ F ∧ ¬ Covered e c t₁ F i))
      (t := Q.filter (fun i => i ∉ F ∧ Covered e c t₁ F i)) (by
        rw [disjoint_left]; intro x h1 h2
        exact (mem_filter.mp h1).2.2 (mem_filter.mp h2).2.2)
    rw [hdisj] at hpart
    have h1 := card_le_card hsub
    have h2 := card_union_le F (Q.filter (fun i => i ∉ F ∧ ¬ Covered e c t₁ F i))
    have h3 : ((filterSet Cov Q F).card : ℝ) ≤ F.card +
        ((Q.filter (fun i => i ∉ F ∧ ¬ Covered e c t₁ F i)).card : ℝ) := by
      exact_mod_cast h1.trans h2
    have h4 : ((Q.filter (fun i => i ∉ F ∧ ¬ Covered e c t₁ F i)).card : ℝ) +
        (Q.filter (fun i => i ∉ F ∧ Covered e c t₁ F i)).card + F.card ≤ Q.card := by
      exact_mod_cast hpart
    linarith
  refine hsplit.trans ((pr_exists_le hp0 hp1 Q _ _).trans ?_)
  rw [sum_pair (by decide)]
  simp only [ite_true, Bool.false_eq_true, ite_false]
  exact add_le_add (shrink_prob hmono hc0 hcB hBc hm Q K m₃ hK hQ hΛ hties hM hp0 hp1)
    (pr_card_ge hp0 hp1 Q a)

end ProbMain

end Pool.P0040
