import Pool.Prelude

/-!
# The Peng–Rubinstein filter lemma (PR23, Lemma 4.4 core), with its probability bound

Pool-based learners keep their memory small by filtering: experts that are *covered* by a random
subset `F` of the pool are evicted. This file proves that a random filter covers many experts.

Setting: a finite pool `Q` of experts with **distinct** entry times `ent` (injective on `Q`; ties
between experts entering in the same epoch can be removed by refining the time grid), a current time
`t > ent i`, and interval losses `Lf i a b` (loss of `i` on `[a, b)`) that are additive, nonnegative
and bounded by `Λ` for experts of `Q` on intervals ending at or before `t` (hypothesis
`hΛ : ∀ i ∈ Q, ∀ a b, b ≤ t → Lf i a b ≤ Λ`; the raw table `Σ_{e∈[a,b)} c i e` with `c ∈ [0,1]`
satisfies it with `Λ = t`). The cover margin is the constant `1`, and all statements use TRUE
losses; estimated losses, length-dependent margins and tied entry times need separate reductions
(not proved here).

* `ChainCov F a c`: `[a, t)` is covered by a chain of filters of `F` of total cost `≤ c`; each segment
  uses a filter that entered no later than the segment start, and segment boundaries are entry
  times of filters. `Covered F j`: such a chain from `ent j` with cost `≤ Lf j (ent j) t + 1`.
* The pivot construction is a function of a pivot prefix (`st`): `Dset` (comparable earlier experts at
  level `r`, threshold `2 ^ r`), `Rset` (experts with at least `d` of them).
* `filter_det` (deterministic core): if `F` meets every large comparable set (`hE1`) and every set of
  `≥ d+1` later experts (`hE3`), for every prefix of length `≤ rmax` with entries in `Q`, then at least
  `c - |F|` experts of `Q \ F` are covered, provided `Λ ≤ 2 ^ rmax` and
  `rmax (c + 2d + 1) + c + d + 1 ≤ |Q|`.
* `filter_prob`: if every expert of `Q` joins `F` independently with probability `p` (law `wt`), the
  probability that fewer than `c - |F|` experts of `Q \ F` are covered is at most
  `(|Q| + 1) ^ rmax · 2 |Q| (1 - p) ^ d`. The events of `filter_det` depend on `F` only through `F`
  restricted to sets fixed by the prefix, so a union bound over the `≤ (|Q|+1)^rmax` prefixes works.
-/

namespace Pool.P0037

variable {ι : Type} [DecidableEq ι]
variable (ent : ι → ℕ) (t : ℕ) (Lf : ι → ℕ → ℕ → ℝ)

/-- `ChainCov F a c`: the interval `[a, t)` is covered by a chain of filters from `F` of total cost
at most `c`; every segment `[s, s')` uses a filter that entered no later than `s`, and every segment
boundary is the entry time of a filter. -/
inductive ChainCov (F : Finset ι) : ℕ → ℝ → Prop
  | last {f : ι} {a : ℕ} {c : ℝ} : f ∈ F → ent f ≤ a → Lf f a t ≤ c → ChainCov F a c
  | cons {f : ι} {a : ℕ} {c : ℝ} (g : ι) (c' : ℝ) : f ∈ F → ent f ≤ a → g ∈ F → a < ent g →
      ChainCov F (ent g) c' → Lf f a (ent g) + c' ≤ c → ChainCov F a c

/-- Expert `j` is covered by `F` (margin `1`). -/
def Covered (F : Finset ι) (j : ι) : Prop := ChainCov ent t Lf F (ent j) (Lf j (ent j) t + 1)

/-- Comparable earlier experts at level `r` relative to the time `τ`. -/
noncomputable def Dset (W : Finset ι) (τ r : ℕ) (i : ι) : Finset ι :=
  W.filter (fun k => k ≠ i ∧ ent k < ent i ∧ Lf k (ent i) τ - 2 ^ r ≤ Lf i (ent i) τ)

/-- Experts with at least `d` comparable earlier experts. -/
noncomputable def Rset (d : ℕ) (W : Finset ι) (τ r : ℕ) : Finset ι :=
  W.filter (fun i => d ≤ (Dset ent Lf W τ r i).card)

/-- The pivot state after a prefix of pivots (most recent first): the surviving set and the
current time boundary. -/
noncomputable def st (d : ℕ) (Q : Finset ι) : List ι → Finset ι × ℕ
  | [] => (Q, t)
  | j :: js =>
      let W := (st d Q js).1
      let τ := (st d Q js).2
      let r := js.length
      let R := Rset ent Lf d W τ r
      let O := (W \ R).filter (fun i => ent j ≤ ent i)
      (W \ (R ∪ O ∪ Dset ent Lf W τ r j), ent j)

variable {ent t Lf}

lemma ChainCov.mono {F : Finset ι} {a : ℕ} {c c' : ℝ} (h : ChainCov ent t Lf F a c) (hc : c ≤ c') :
    ChainCov ent t Lf F a c' := by
  cases h with
  | last hf ha hL => exact ChainCov.last hf ha (hL.trans hc)
  | cons g c₀ hf ha hg hag hch hL => exact ChainCov.cons g c₀ hf ha hg hag hch (hL.trans hc)

/-- The invariant of the pivot construction at level `r`. -/
structure Inv (F W : Finset ι) (τ r : ℕ) (tc : ℝ) : Prop where
  hτ : τ ≤ t
  hlt : ∀ i ∈ W, ent i < τ
  htail : (r = 0 ∧ τ = t ∧ tc = 0) ∨ (∃ g ∈ F, τ = ent g ∧ ChainCov ent t Lf F τ tc)
  hbound : ∀ i ∈ W, tc ≤ Lf i τ t - (2 ^ r - 1)

variable (hadd : ∀ i a b c, a ≤ b → b ≤ c → Lf i a c = Lf i a b + Lf i b c)
include hadd

/-- **Case 1**: an expert with a comparable earlier filter is covered. -/
lemma covered_of_D {F W : Finset ι} {τ r : ℕ} {tc : ℝ} (hI : Inv (ent := ent) (t := t) (Lf := Lf) F W τ r tc)
    {i k : ι} (hi : i ∈ W) (hk : k ∈ Dset ent Lf W τ r i) (hkF : k ∈ F) :
    Covered ent t Lf F i := by
  simp only [Dset, Finset.mem_filter] at hk
  obtain ⟨-, -, hki, hLk⟩ := hk
  have hiτ := hI.hlt i hi
  have hb := hI.hbound i hi
  have hsplit := hadd i (ent i) τ t hiτ.le hI.hτ
  unfold Covered
  rcases hI.htail with ⟨hr, hτt, htc⟩ | ⟨g, hg, hτg, hch⟩
  · subst hr; subst hτt
    refine ChainCov.last hkF hki.le ?_
    simp at hLk; linarith
  · refine ChainCov.cons g tc hkF hki.le hg (by rw [← hτg]; exact hiτ) (by rw [← hτg]; exact hch) ?_
    rw [← hτg]
    linarith

omit hadd in
lemma st_cons (d : ℕ) (Q : Finset ι) (j : ι) (js : List ι) :
    st ent t Lf d Q (j :: js) =
      ((st ent t Lf d Q js).1 \ (Rset ent Lf d (st ent t Lf d Q js).1 (st ent t Lf d Q js).2 js.length ∪
        ((st ent t Lf d Q js).1 \ Rset ent Lf d (st ent t Lf d Q js).1 (st ent t Lf d Q js).2 js.length).filter
          (fun i => ent j ≤ ent i) ∪
        Dset ent Lf (st ent t Lf d Q js).1 (st ent t Lf d Q js).2 js.length j), ent j) := rfl

/-- **Step**: if `j` is a filter of `W \ R` with the latest entry, the invariant passes to the next
level with the tail cost `Lf j (ent j) τ + tc`. -/
lemma inv_step {F W : Finset ι} {τ r : ℕ} {tc : ℝ} (d : ℕ)
    (hI : Inv (ent := ent) (t := t) (Lf := Lf) F W τ r tc)
    {j : ι} (hjS : j ∈ W \ Rset ent Lf d W τ r) (hjF : j ∈ F) :
    Inv (ent := ent) (t := t) (Lf := Lf) F
      (W \ (Rset ent Lf d W τ r ∪ (W \ Rset ent Lf d W τ r).filter (fun i => ent j ≤ ent i) ∪
        Dset ent Lf W τ r j)) (ent j) (r + 1) (Lf j (ent j) τ + tc) := by
  have hjW : j ∈ W := (Finset.mem_sdiff.1 hjS).1
  have hjτ := hI.hlt j hjW
  refine ⟨hjτ.le.trans hI.hτ, ?_, ?_, ?_⟩
  · intro i hi
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter, not_or] at hi
    obtain ⟨hiW, ⟨hiR, hiO⟩, -⟩ := hi
    by_contra hge; push_neg at hge
    exact hiO ⟨⟨hiW, hiR⟩, hge⟩
  · right
    refine ⟨j, hjF, rfl, ?_⟩
    rcases hI.htail with ⟨hr, hτt, htc⟩ | ⟨g, hg, hτg, hch⟩
    · subst hτt; subst htc
      exact ChainCov.last hjF le_rfl (by simp)
    · exact ChainCov.cons g tc hjF le_rfl hg (by rw [← hτg]; exact hjτ) (by rw [← hτg]; exact hch)
        (by rw [← hτg])
  · intro i hi
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter, not_or] at hi
    obtain ⟨hiW, ⟨hiR, hiO⟩, hiD⟩ := hi
    have hij : ent i < ent j := by
      by_contra hge; push_neg at hge; exact hiO ⟨⟨hiW, hiR⟩, hge⟩
    have hne : i ≠ j := fun h => by subst h; exact lt_irrefl _ hij
    have hnotD : ¬ (Lf i (ent j) τ - 2 ^ r ≤ Lf j (ent j) τ) := by
      intro h; apply hiD; simp only [Dset, Finset.mem_filter]; exact ⟨hiW, hne, hij, h⟩
    push_neg at hnotD
    have hb := hI.hbound i hiW
    have hsplit := hadd i (ent j) τ t hjτ.le hI.hτ
    rw [pow_succ]
    linarith

omit [DecidableEq ι] hadd in
/-- At most `d` members of `W` have fewer than `d` members of `W` entering strictly earlier. -/
lemma card_few_earlier (W : Finset ι) (hinj : Set.InjOn ent W) (d : ℕ) :
    (W.filter (fun i => (W.filter (fun k => ent k < ent i)).card < d)).card ≤ d := by
  classical
  set X := W.filter (fun i => (W.filter (fun k => ent k < ent i)).card < d)
  have hmaps : ∀ i ∈ X, (W.filter (fun k => ent k < ent i)).card ∈ Finset.range d := by
    intro i hi; simp only [X, Finset.mem_filter] at hi; exact Finset.mem_range.2 hi.2
  have hinjX : Set.InjOn (fun i => (W.filter (fun k => ent k < ent i)).card) X := by
    intro i hi i' hi' heq
    simp only [X, Finset.coe_filter, Set.mem_setOf_eq] at hi hi'
    by_contra hne
    have hent : ent i ≠ ent i' := fun h => hne (hinj hi.1 hi'.1 h)
    rcases lt_or_gt_of_ne hent with hlt | hlt
    · have hsub : W.filter (fun k => ent k < ent i) ⊂ W.filter (fun k => ent k < ent i') := by
        refine Finset.ssubset_iff_subset_ne.2 ⟨fun k hk => ?_, fun h => ?_⟩
        · simp only [Finset.mem_filter] at hk ⊢; exact ⟨hk.1, hk.2.trans hlt⟩
        · have : i ∈ W.filter (fun k => ent k < ent i') := Finset.mem_filter.2 ⟨hi.1, hlt⟩
          rw [← h] at this; simp at this
      exact absurd heq (Finset.card_lt_card hsub).ne
    · have hsub : W.filter (fun k => ent k < ent i') ⊂ W.filter (fun k => ent k < ent i) := by
        refine Finset.ssubset_iff_subset_ne.2 ⟨fun k hk => ?_, fun h => ?_⟩
        · simp only [Finset.mem_filter] at hk ⊢; exact ⟨hk.1, hk.2.trans hlt⟩
        · have : i' ∈ W.filter (fun k => ent k < ent i) := Finset.mem_filter.2 ⟨hi'.1, hlt⟩
          rw [← h] at this; simp at this
      exact absurd heq.symm (Finset.card_lt_card hsub).ne
  calc X.card ≤ (Finset.range d).card := Finset.card_le_card_of_injOn _ hmaps hinjX
    _ = d := Finset.card_range d

omit hadd in
/-- At a level `r` with `2 ^ r ≥ Λ`, every expert is comparable with every earlier one, so at most
`d` experts of `W` are outside `R`. -/
lemma card_sdiff_R_le (W : Finset ι) (hinj : Set.InjOn ent W) (τ r d : ℕ) (Λ : ℝ)
    (hnn : ∀ i a b, 0 ≤ Lf i a b) (hΛ : ∀ k ∈ W, ∀ i ∈ W, Lf k (ent i) τ ≤ Λ) (hr : Λ ≤ 2 ^ r) :
    (W \ Rset ent Lf d W τ r).card ≤ d := by
  classical
  refine le_trans (Finset.card_le_card ?_) (card_few_earlier W hinj d)
  intro i hi
  simp only [Finset.mem_sdiff, Rset, Finset.mem_filter, not_and, not_le] at hi
  obtain ⟨hiW, hlt⟩ := hi
  refine Finset.mem_filter.2 ⟨hiW, lt_of_le_of_lt (Finset.card_le_card ?_) (hlt hiW)⟩
  intro k hk
  simp only [Finset.mem_filter] at hk
  simp only [Dset, Finset.mem_filter]
  refine ⟨hk.1, fun h => by subst h; exact lt_irrefl _ hk.2, hk.2, ?_⟩
  have := hΛ k hk.1 i hiW; have := hnn i (ent i) τ; linarith

open Classical in
/-- **Filter lemma, deterministic core.** If the filter set `F ⊆ Q` meets every large comparable
set (`hE1`) and leaves few experts after its latest member (`hE3`), for every pivot prefix, then
at least `c - |F|` experts of `Q \ F` are covered by `F`. -/
theorem filter_det (Q F : Finset ι) (hFQ : F ⊆ Q) (hinj : Set.InjOn ent Q)
    (hQt : ∀ i ∈ Q, ent i < t) (hnn : ∀ i a b, 0 ≤ Lf i a b) (Λ : ℝ)
    (hΛ : ∀ i ∈ Q, ∀ a b, b ≤ t → Lf i a b ≤ Λ)
    (c d rmax : ℕ) (hrmax : Λ ≤ 2 ^ rmax)
    (hE1 : ∀ js : List ι, js.length ≤ rmax → (∀ x ∈ js, x ∈ Q) → ∀ i ∈ Rset ent Lf d (st ent t Lf d Q js).1 (st ent t Lf d Q js).2 js.length,
      (Dset ent Lf (st ent t Lf d Q js).1 (st ent t Lf d Q js).2 js.length i ∩ F).Nonempty)
    (hE3 : ∀ js : List ι, js.length ≤ rmax → (∀ x ∈ js, x ∈ Q) → ∀ i ∈ (st ent t Lf d Q js).1 \
        Rset ent Lf d (st ent t Lf d Q js).1 (st ent t Lf d Q js).2 js.length,
      d + 1 ≤ (((st ent t Lf d Q js).1 \
        Rset ent Lf d (st ent t Lf d Q js).1 (st ent t Lf d Q js).2 js.length).filter
          (fun k => ent i < ent k)).card →
      ((((st ent t Lf d Q js).1 \
        Rset ent Lf d (st ent t Lf d Q js).1 (st ent t Lf d Q js).2 js.length).filter
          (fun k => ent i < ent k)) ∩ F).Nonempty)
    (hsize : rmax * (c + 2 * d + 1) + c + d + 1 ≤ Q.card) :
    c ≤ ((Q \ F).filter (fun i => Covered ent t Lf F i)).card + F.card := by
  -- Case 1 at any prefix
  have case1 : ∀ (js : List ι) (tc : ℝ), js.length ≤ rmax → (∀ x ∈ js, x ∈ Q) →
      Inv (ent := ent) (t := t) (Lf := Lf) F (st ent t Lf d Q js).1 (st ent t Lf d Q js).2 js.length tc →
      (st ent t Lf d Q js).1 ⊆ Q →
      c ≤ (Rset ent Lf d (st ent t Lf d Q js).1 (st ent t Lf d Q js).2 js.length).card →
      c ≤ ((Q \ F).filter (fun i => Covered ent t Lf F i)).card + F.card := by
    intro js tc hjl hjQ hI hWQ hc
    set R := Rset ent Lf d (st ent t Lf d Q js).1 (st ent t Lf d Q js).2 js.length
    have hsub : R \ F ⊆ (Q \ F).filter (fun i => Covered ent t Lf F i) := by
      intro i hi
      have hiR := (Finset.mem_sdiff.1 hi).1
      have hiW : i ∈ (st ent t Lf d Q js).1 := (Finset.mem_filter.1 hiR).1
      obtain ⟨k, hk⟩ := hE1 js hjl hjQ i hiR
      rw [Finset.mem_inter] at hk
      refine Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨hWQ hiW, (Finset.mem_sdiff.1 hi).2⟩, ?_⟩
      exact covered_of_D hadd hI hiW hk.1 hk.2
    have h1 := Finset.card_le_card hsub
    have h2 : R.card ≤ (R \ F).card + F.card := Finset.card_le_card_sdiff_add_card
    omega
  -- the level induction
  have claim : ∀ r ≤ rmax, (c ≤ ((Q \ F).filter (fun i => Covered ent t Lf F i)).card + F.card) ∨
      ∃ js : List ι, js.length = r ∧ (∀ x ∈ js, x ∈ Q) ∧ ∃ tc, Inv (ent := ent) (t := t) (Lf := Lf) F
        (st ent t Lf d Q js).1 (st ent t Lf d Q js).2 r tc ∧ (st ent t Lf d Q js).1 ⊆ Q ∧
        Q.card ≤ (st ent t Lf d Q js).1.card + r * (c + 2 * d + 1) := by
    intro r
    induction r with
    | zero =>
      intro _
      right
      refine ⟨[], rfl, by simp, 0, ⟨le_rfl, ?_, Or.inl ⟨rfl, rfl, rfl⟩, ?_⟩, subset_rfl, by simp [st]⟩
      · intro i hi; exact hQt i hi
      · intro i _
        show (0:ℝ) ≤ Lf i t t - (2 ^ 0 - 1)
        norm_num; exact hnn i t t
    | succ r ih =>
      intro hr
      rcases ih (by omega) with hgoal | ⟨js, hlen, hjQ, tc, hI, hWQ, hcard⟩
      · exact Or.inl hgoal
      have hjl : js.length ≤ rmax := by omega
      set W := (st ent t Lf d Q js).1 with hW
      set τ := (st ent t Lf d Q js).2 with hτ
      set R := Rset ent Lf d W τ r with hR
      by_cases hc : c ≤ R.card
      · left; exact case1 js tc hjl hjQ (by rw [hlen]; exact hI) hWQ (by rw [hlen]; exact hc)
      push_neg at hc
      set S := W \ R with hS
      have hE3' := hE3 js hjl hjQ
      rw [hlen] at hE3'
      have hSQ : S ⊆ Q := fun i hi => hWQ (Finset.mem_sdiff.1 hi).1
      by_cases hne : (S ∩ F).Nonempty
      · obtain ⟨j, hjSF, hjmax⟩ := Finset.exists_max_image (S ∩ F) ent hne
        rw [Finset.mem_inter] at hjSF
        right
        refine ⟨j :: js, by simp [hlen], ?_, Lf j (ent j) τ + tc, ?_, ?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.1 hx with h | h
          · subst h; exact hSQ hjSF.1
          · exact hjQ x h
        · rw [st_cons, hlen]
          exact inv_step hadd d hI hjSF.1 hjSF.2
        · rw [st_cons]; exact fun i hi => hWQ (Finset.mem_sdiff.1 hi).1
        · rw [st_cons, hlen]
          set O := S.filter (fun i => ent j ≤ ent i) with hO
          have hOle : O.card ≤ d + 1 := by
            set A := S.filter (fun k => ent j < ent k)
            have hA : A.card ≤ d := by
              by_contra hlt; push_neg at hlt
              obtain ⟨f, hf⟩ := hE3' j hjSF.1 hlt
              rw [Finset.mem_inter, Finset.mem_filter] at hf
              have := hjmax f (Finset.mem_inter.2 ⟨hf.1.1, hf.2⟩)
              omega
            have hsubO : O ⊆ insert j A := by
              intro i hi
              rw [Finset.mem_filter] at hi
              rcases eq_or_lt_of_le hi.2 with h | h
              · have : i = j := hinj (hSQ hi.1) (hSQ hjSF.1) h.symm
                exact Finset.mem_insert.2 (Or.inl this)
              · exact Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hi.1, h⟩)
            calc O.card ≤ (insert j A).card := Finset.card_le_card hsubO
              _ ≤ A.card + 1 := Finset.card_insert_le _ _
              _ ≤ d + 1 := by omega
          have hDle : (Dset ent Lf W τ r j).card ≤ d := by
            have := (Finset.mem_sdiff.1 hjSF.1).2
            simp only [hR, Rset, Finset.mem_filter, not_and, not_le] at this
            exact (this (Finset.mem_sdiff.1 hjSF.1).1).le
          have hU : (R ∪ O ∪ Dset ent Lf W τ r j).card ≤ R.card + O.card + (Dset ent Lf W τ r j).card :=
            (Finset.card_union_le _ _).trans (by
              have := Finset.card_union_le R O; omega)
          have hsd : W.card ≤ (W \ (R ∪ O ∪ Dset ent Lf W τ r j)).card + (R ∪ O ∪ Dset ent Lf W τ r j).card :=
            Finset.card_le_card_sdiff_add_card
          have : Q.card ≤ W.card + r * (c + 2 * d + 1) := hcard
          simp only at this ⊢
          nlinarith
      · exfalso
        rw [Finset.not_nonempty_iff_eq_empty] at hne
        have hSle : S.card ≤ d + 1 := by
          by_contra hlt; push_neg at hlt
          have hSne : S.Nonempty := Finset.card_pos.1 (by omega)
          obtain ⟨i, hiS, himin⟩ := Finset.exists_min_image S ent hSne
          have hfil : S.filter (fun k => ent i < ent k) = S.erase i := by
            ext k
            simp only [Finset.mem_filter, Finset.mem_erase]
            constructor
            · rintro ⟨hk, hlt'⟩; exact ⟨fun h => by subst h; exact lt_irrefl _ hlt', hk⟩
            · rintro ⟨hne', hk⟩
              refine ⟨hk, lt_of_le_of_ne (himin k hk) fun h => hne' ?_⟩
              exact hinj (hSQ hk) (hSQ hiS) h.symm
          have hcard : d + 1 ≤ (S.filter (fun k => ent i < ent k)).card := by
            rw [hfil, Finset.card_erase_of_mem hiS]; omega
          obtain ⟨f, hf⟩ := hE3' i hiS hcard
          rw [Finset.mem_inter, Finset.mem_filter] at hf
          have : f ∈ S ∩ F := Finset.mem_inter.2 ⟨hf.1.1, hf.2⟩
          rw [hne] at this; simp at this
        have hWle : W.card ≤ S.card + R.card := by
          have := Finset.card_le_card_sdiff_add_card (s := W) (t := R); simpa [hS] using this
        have : Q.card ≤ W.card + r * (c + 2 * d + 1) := hcard
        have hrr : r * (c + 2 * d + 1) ≤ rmax * (c + 2 * d + 1) := Nat.mul_le_mul_right _ (by omega)
        omega
  -- termination at level rmax
  rcases claim rmax le_rfl with hgoal | ⟨js, hlen, hjQ, tc, hI, hWQ, hcard⟩
  · exact hgoal
  have hsdR := card_sdiff_R_le (Lf := Lf) (st ent t Lf d Q js).1 (hinj.mono (by exact_mod_cast hWQ))
    (st ent t Lf d Q js).2 rmax d Λ hnn (fun k hk _ _ => hΛ k (hWQ hk) _ _ hI.hτ) hrmax
  refine case1 js tc hlen.le hjQ (by rw [hlen]; exact hI) hWQ ?_
  rw [hlen]
  have h2 := Finset.card_le_card_sdiff_add_card (s := (st ent t Lf d Q js).1)
    (t := Rset ent Lf d (st ent t Lf d Q js).1 (st ent t Lf d Q js).2 rmax)
  omega

/-! ### The random filter: each expert of `Q` independently with probability `p` -/

omit hadd in
/-- Weight of the filter set `F ⊆ Q`. -/
noncomputable def wt (p : ℝ) (Q F : Finset ι) : ℝ := p ^ F.card * (1 - p) ^ (Q.card - F.card)

omit hadd in
lemma wt_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (Q F : Finset ι) : 0 ≤ wt p Q F :=
  mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (by linarith) _)

omit hadd in
lemma sum_wt (p : ℝ) (Q : Finset ι) : ∑ F ∈ Q.powerset, wt p Q F = 1 := by
  rw [show (∑ F ∈ Q.powerset, wt p Q F) = (p + (1 - p)) ^ Q.card from
    Finset.sum_pow_mul_eq_add_pow p (1 - p) Q]
  simp

omit hadd in
/-- The filter misses a fixed set `S ⊆ Q` with probability `(1 - p) ^ |S|`. -/
lemma prob_miss (p : ℝ) {Q S : Finset ι} (hS : S ⊆ Q) :
    ∑ F ∈ Q.powerset.filter (fun F => S ∩ F = ∅), wt p Q F = (1 - p) ^ S.card := by
  have hset : Q.powerset.filter (fun F => S ∩ F = ∅) = (Q \ S).powerset := by
    ext F
    simp only [Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨hFQ, hSF⟩ x hx
      refine Finset.mem_sdiff.2 ⟨hFQ hx, fun hxS => ?_⟩
      have : x ∈ S ∩ F := Finset.mem_inter.2 ⟨hxS, hx⟩
      rw [hSF] at this; simp at this
    · intro hF
      refine ⟨hF.trans Finset.sdiff_subset, ?_⟩
      ext x; simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
      intro hxS hxF; exact (Finset.mem_sdiff.1 (hF hxF)).2 hxS
  rw [hset]
  have hcard : Q.card = (Q \ S).card + S.card := by
    rw [Finset.card_sdiff_of_subset hS]; have := Finset.card_le_card hS; omega
  calc ∑ F ∈ (Q \ S).powerset, wt p Q F
      = ∑ F ∈ (Q \ S).powerset, (1 - p) ^ S.card * (p ^ F.card * (1 - p) ^ ((Q \ S).card - F.card)) := by
        refine Finset.sum_congr rfl fun F hF => ?_
        have hFc : F.card ≤ (Q \ S).card := Finset.card_le_card (Finset.mem_powerset.1 hF)
        unfold wt
        rw [show Q.card - F.card = S.card + ((Q \ S).card - F.card) by omega, pow_add]
        ring
    _ = (1 - p) ^ S.card := by
        rw [← Finset.mul_sum, Finset.sum_pow_mul_eq_add_pow]; simp

omit hadd in
/-- Union bound for the filter law. -/
lemma prob_exists_le {α : Type} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (Q : Finset ι) (X : Finset α)
    (bad : α → Finset ι → Prop) [∀ x F, Decidable (bad x F)] :
    ∑ F ∈ Q.powerset.filter (fun F => ∃ x ∈ X, bad x F), wt p Q F ≤
      ∑ x ∈ X, ∑ F ∈ Q.powerset.filter (fun F => bad x F), wt p Q F := by
  rw [Finset.sum_comm' (t' := Q.powerset) (s' := fun F => X.filter (fun x => bad x F))
    (h := by intro x F; simp only [Finset.mem_filter]; tauto)]
  rw [Finset.sum_filter]
  refine Finset.sum_le_sum fun F _ => ?_
  split_ifs with h
  · obtain ⟨x, hx, hb⟩ := h
    rw [Finset.sum_const]
    have : 1 ≤ (X.filter (fun x => bad x F)).card :=
      Finset.card_pos.2 ⟨x, Finset.mem_filter.2 ⟨hx, hb⟩⟩
    rw [nsmul_eq_mul]
    have h1 : (1 : ℝ) ≤ ((X.filter (fun x => bad x F)).card : ℝ) := by exact_mod_cast this
    nlinarith [wt_nonneg hp0 hp1 Q F]
  · exact Finset.sum_nonneg fun _ _ => wt_nonneg hp0 hp1 Q F

omit hadd in
/-- All lists of length at most `r` with entries in `Q`. -/
def prefixes (Q : Finset ι) : ℕ → Finset (List ι)
  | 0 => {[]}
  | r + 1 => prefixes Q r ∪ (Q ×ˢ prefixes Q r).image (fun x => x.1 :: x.2)

omit hadd in
lemma mem_prefixes (Q : Finset ι) : ∀ (r : ℕ) (js : List ι), js.length ≤ r → (∀ x ∈ js, x ∈ Q) →
    js ∈ prefixes Q r
  | 0, js, hl, _ => by simp [prefixes, List.length_eq_zero_iff.1 (Nat.le_zero.1 hl)]
  | r + 1, [], _, _ => by
      simp only [prefixes, Finset.mem_union]; left; exact mem_prefixes Q r [] (by simp) (by simp)
  | r + 1, j :: js, hl, hQ => by
      simp only [prefixes, Finset.mem_union, Finset.mem_image, Finset.mem_product]
      right
      refine ⟨(j, js), ⟨hQ j (by simp), mem_prefixes Q r js (by simp at hl; omega)
        (fun x hx => hQ x (by simp [hx]))⟩, rfl⟩

omit hadd in
lemma card_prefixes (Q : Finset ι) : ∀ r, (prefixes Q r).card ≤ (Q.card + 1) ^ r
  | 0 => by simp [prefixes]
  | r + 1 => by
      simp only [prefixes]
      calc (prefixes Q r ∪ (Q ×ˢ prefixes Q r).image (fun x => x.1 :: x.2)).card
          ≤ (prefixes Q r).card + (Q ×ˢ prefixes Q r).card :=
            (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
        _ = (prefixes Q r).card * (Q.card + 1) := by rw [Finset.card_product]; ring
        _ ≤ (Q.card + 1) ^ r * (Q.card + 1) := Nat.mul_le_mul_right _ (card_prefixes Q r)
        _ = (Q.card + 1) ^ (r + 1) := by ring

omit hadd in
lemma st_sub (d : ℕ) (Q : Finset ι) : ∀ js : List ι, (st ent t Lf d Q js).1 ⊆ Q
  | [] => subset_rfl
  | j :: js => by rw [st_cons]; exact Finset.sdiff_subset.trans (st_sub d Q js)

omit hadd in
lemma sum_filter_or_le {β : Type} [DecidableEq β] (s : Finset β) (f : β → ℝ) (hf : ∀ x, 0 ≤ f x)
    (P R : β → Prop) [DecidablePred P] [DecidablePred R] :
    ∑ x ∈ s.filter (fun x => P x ∨ R x), f x ≤ ∑ x ∈ s.filter P, f x + ∑ x ∈ s.filter R, f x := by
  rw [Finset.filter_or, ← Finset.sum_union_inter]
  have : 0 ≤ ∑ x ∈ s.filter P ∩ s.filter R, f x := Finset.sum_nonneg fun x _ => hf x
  linarith

open Classical in
/-- **Filter lemma (probabilistic form).** If each expert of `Q` joins the filter independently with
probability `p`, the probability that fewer than `c - |F|` experts of `Q \ F` are covered is at
most `(|Q| + 1) ^ rmax · 2 |Q| (1 - p) ^ d`. -/
theorem filter_prob (Q : Finset ι) (hinj : Set.InjOn ent Q)
    (hQt : ∀ i ∈ Q, ent i < t) (hnn : ∀ i a b, 0 ≤ Lf i a b) (Λ : ℝ)
    (hΛ : ∀ i ∈ Q, ∀ a b, b ≤ t → Lf i a b ≤ Λ)
    (c d rmax : ℕ) (hrmax : Λ ≤ 2 ^ rmax) (hsize : rmax * (c + 2 * d + 1) + c + d + 1 ≤ Q.card)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∑ F ∈ Q.powerset.filter
        (fun F => ¬ c ≤ ((Q \ F).filter (fun i => Covered ent t Lf F i)).card + F.card), wt p Q F
      ≤ (Q.card + 1) ^ rmax * (2 * Q.card * (1 - p) ^ d) := by
  set W : List ι → Finset ι := fun js => (st ent t Lf d Q js).1
  set τ : List ι → ℕ := fun js => (st ent t Lf d Q js).2
  set R : List ι → Finset ι := fun js => Rset ent Lf d (W js) (τ js) js.length
  set D : List ι → ι → Finset ι := fun js i => Dset ent Lf (W js) (τ js) js.length i
  set A : List ι → ι → Finset ι := fun js i => (W js \ R js).filter (fun k => ent i < ent k)
  set bad1 : List ι → Finset ι → Prop := fun js F => ∃ i ∈ R js, D js i ∩ F = ∅
  set bad3 : List ι → Finset ι → Prop := fun js F => ∃ i ∈ W js \ R js, d + 1 ≤ (A js i).card ∧ A js i ∩ F = ∅
  have hp1' : 0 ≤ 1 - p := by linarith
  -- the failure event is contained in the union of the prefix events
  have hsub : Q.powerset.filter
        (fun F => ¬ c ≤ ((Q \ F).filter (fun i => Covered ent t Lf F i)).card + F.card) ⊆
      Q.powerset.filter (fun F => (∃ js ∈ prefixes Q rmax, bad1 js F) ∨ (∃ js ∈ prefixes Q rmax, bad3 js F)) := by
    intro F hF
    rw [Finset.mem_filter] at hF ⊢
    refine ⟨hF.1, ?_⟩
    by_contra hno
    push_neg at hno
    apply hF.2
    refine filter_det hadd Q F (Finset.mem_powerset.1 hF.1) hinj hQt hnn Λ hΛ c d rmax hrmax ?_ ?_ hsize
    · intro js hl hjQ i hi
      have := hno.1 js (mem_prefixes Q rmax js hl hjQ)
      by_contra hem
      rw [Finset.not_nonempty_iff_eq_empty] at hem
      exact this ⟨i, hi, hem⟩
    · intro js hl hjQ i hi hcard
      have := hno.2 js (mem_prefixes Q rmax js hl hjQ)
      by_contra hem
      rw [Finset.not_nonempty_iff_eq_empty] at hem
      exact this ⟨i, hi, hcard, hem⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun F _ _ => wt_nonneg hp0 hp1 Q F)).trans ?_
  refine (sum_filter_or_le _ _ (fun F => wt_nonneg hp0 hp1 Q F) _ _).trans ?_
  have hb1 : ∀ js, ∑ F ∈ Q.powerset.filter (bad1 js), wt p Q F ≤ Q.card * (1 - p) ^ d := by
    intro js
    refine (prob_exists_le p hp0 hp1 Q (R js) (fun i F => D js i ∩ F = ∅)).trans ?_
    calc ∑ i ∈ R js, ∑ F ∈ Q.powerset.filter (fun F => D js i ∩ F = ∅), wt p Q F
        = ∑ i ∈ R js, (1 - p) ^ (D js i).card := Finset.sum_congr rfl fun i _ =>
          prob_miss p ((Finset.filter_subset _ _).trans (st_sub d Q js))
      _ ≤ ∑ _i ∈ R js, (1 - p) ^ d := Finset.sum_le_sum fun i hi =>
          pow_le_pow_of_le_one hp1' (by linarith) (Finset.mem_filter.1 hi).2
      _ = (R js).card * (1 - p) ^ d := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ Q.card * (1 - p) ^ d := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hp1' _)
          exact_mod_cast Finset.card_le_card ((Finset.filter_subset _ _).trans (st_sub d Q js))
  have hb3 : ∀ js, ∑ F ∈ Q.powerset.filter (bad3 js), wt p Q F ≤ Q.card * (1 - p) ^ d := by
    intro js
    have hAQ : ∀ i, A js i ⊆ Q := fun i =>
      (Finset.filter_subset _ _).trans (Finset.sdiff_subset.trans (st_sub d Q js))
    have hmono : Q.powerset.filter (bad3 js) ⊆
        Q.powerset.filter (fun F => ∃ i ∈ (W js \ R js).filter (fun i => d + 1 ≤ (A js i).card),
          A js i ∩ F = ∅) := by
      intro F hF
      simp only [Finset.mem_filter] at hF ⊢
      obtain ⟨hFQ, i, hi, hc, he⟩ := hF
      exact ⟨hFQ, i, ⟨hi, hc⟩, he⟩
    refine (Finset.sum_le_sum_of_subset_of_nonneg hmono (fun F _ _ => wt_nonneg hp0 hp1 Q F)).trans ?_
    refine (prob_exists_le p hp0 hp1 Q _ (fun i F => A js i ∩ F = ∅)).trans ?_
    calc ∑ i ∈ (W js \ R js).filter (fun i => d + 1 ≤ (A js i).card),
          ∑ F ∈ Q.powerset.filter (fun F => A js i ∩ F = ∅), wt p Q F
        = ∑ i ∈ (W js \ R js).filter (fun i => d + 1 ≤ (A js i).card), (1 - p) ^ (A js i).card :=
          Finset.sum_congr rfl fun i _ => prob_miss p (hAQ i)
      _ ≤ ∑ _i ∈ (W js \ R js).filter (fun i => d + 1 ≤ (A js i).card), (1 - p) ^ d :=
          Finset.sum_le_sum fun i hi =>
            pow_le_pow_of_le_one hp1' (by linarith) (by have := (Finset.mem_filter.1 hi).2; omega)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ Q.card * (1 - p) ^ d := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hp1' _)
          exact_mod_cast Finset.card_le_card ((Finset.filter_subset _ _).trans
            (Finset.sdiff_subset.trans (st_sub d Q js)))
  have hu1 := (prob_exists_le p hp0 hp1 Q (prefixes Q rmax) bad1).trans
    (Finset.sum_le_sum fun js _ => hb1 js)
  have hu3 := (prob_exists_le p hp0 hp1 Q (prefixes Q rmax) bad3).trans
    (Finset.sum_le_sum fun js _ => hb3 js)
  rw [Finset.sum_const, nsmul_eq_mul] at hu1 hu3
  have hcardP : ((prefixes Q rmax).card : ℝ) ≤ (Q.card + 1) ^ rmax := by
    exact_mod_cast card_prefixes Q rmax
  have hnn' : 0 ≤ (Q.card : ℝ) * (1 - p) ^ d := mul_nonneg (by positivity) (pow_nonneg hp1' _)
  nlinarith

end Pool.P0037
