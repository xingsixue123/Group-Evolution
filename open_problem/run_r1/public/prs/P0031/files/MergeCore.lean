import Pool.Prelude

/-!
# The Peng–Rubinstein merge lemma: deterministic core

Peng and Rubinstein (FOCS 2023, arXiv:2303.01673, Lemma 4.4) keep a pool of experts small by
repeatedly sampling a random *filter* `F` from the pool and evicting every expert that is
*covered* by `F`. This file proves the combinatorial core of their argument, for an arbitrary
loss table:

* experts `ι` (linearly ordered, the order only breaks ties), entry epochs `E : ι → ℕ`, a current
  epoch `t`, per-epoch losses `c i e ∈ [0, 1]`, a margin `μ`;
* `CoveredBy c E t μ F i`: there is a chain of experts of `F` (each entered by the start of its
  segment, breakpoints at entry times of experts of `F`) from `E i` to `t` whose loss is at most
  the loss of `i` over `[E i, t)` plus `μ` (the covering of their Definition 4.2, with margin `μ`);
* `exists_level_covered`: if the filter `F` is "good" at every level of the pivot construction of
  their proof (`Good`: the sampling events used in their proof; that a random filter is good with
  high probability is NOT proved here, and it needs care because the run depends on `F` through
  the pivots), then at some level `k ≤ ρ` the set `R` of the construction has at least `a` experts
  and **every** expert of `R` is covered by `F`. Members of `R ∩ F` are covered trivially.
* `R_run_subset`: the sets `R` of the run lie in the pool `Q`.
* `card_evicted_ge`: with the eviction rule `evicted` (evict the experts of `Q \ F` covered by
  `F`), at least `a - |F|` experts are evicted. Bounding `|F|` is part of the probabilistic step.

Scope: the losses `c` are TRUE per-epoch losses in `[0, 1]`, and the margin `μ` is uniform over
experts. The bandit pool algorithms of BGWWZ (Definitions 1 and 4) use lifespan-dependent margins
and importance-weighted estimated losses, which need not lie in `[0, 1]`; applying
this file there needs a rescaling and an argument that the estimation errors are absorbed by the
margin. That is not done here.

The pivot construction (`St`, `D`, `R`, `pivot`, `O`, `next`, `run`) follows the proof of their
Lemma 4.4: at level `r` it keeps a set `W` of experts that are all beaten by `2^(m-1) μ` on the
`m`-th pivot interval for every earlier pivot `m` (the invariant `Inv.bound` keeps the summed
form of these inequalities). The probabilistic part (that `Good` holds with high probability) is
not in this file.
-/

open Finset

namespace Pool.P0031

variable {ι : Type} [LinearOrder ι]
set_option linter.unusedSectionVars false

/-- Loss of expert `i` over the epochs `[a, b)`. -/
def L (c : ι → ℕ → ℝ) (i : ι) (a b : ℕ) : ℝ := ∑ e ∈ Ico a b, c i e

/-- Entry order with ties broken by the expert's own order. -/
def key (E : ι → ℕ) (i : ι) : Lex (ℕ × ι) := toLex (E i, i)

omit [LinearOrder ι] in
lemma key_injective (E : ι → ℕ) : Function.Injective (key E) := by
  intro i j h
  simp only [key] at h
  exact (Prod.ext_iff.1 (toLex.injective h)).2

lemma E_le_of_key_lt {E : ι → ℕ} {i j : ι} (h : key E i < key E j) : E i ≤ E j := by
  simp only [key] at h
  rcases Prod.Lex.lt_iff.1 h with h | ⟨h, _⟩
  · exact h.le
  · exact h.le

lemma E_le_of_key_le {E : ι → ℕ} {i j : ι} (h : key E i ≤ key E j) : E i ≤ E j := by
  rcases h.lt_or_eq with h | h
  · exact E_le_of_key_lt h
  · rw [key_injective E h]

/-- Right end of the current interval: the entry time of the latest pivot, or `t`. -/
def top (E : ι → ℕ) (t : ℕ) : List ι → ℕ
  | [] => t
  | p :: _ => E p

/-- Loss of the pivot chain: pivot `p` (head) covers `[E p, top rest)`. -/
def pivChain (c : ι → ℕ → ℝ) (E : ι → ℕ) (t : ℕ) : List ι → ℝ
  | [] => 0
  | p :: rest => L c p (E p) (top E t rest) + pivChain c E t rest

/-- State of the analysis at a level: current set, pivots (latest first). -/
structure St (ι : Type) where
  W : Finset ι
  piv : List ι

section
variable (c : ι → ℕ → ℝ) (E : ι → ℕ) (t : ℕ) (μ : ℝ) (s s' : ℕ) (F : Finset ι)

/-- Slack at the current level `r = piv.length + 1`: `μ · 2^(r-1)`. -/
def slack (st : St ι) : ℝ := μ * 2 ^ st.piv.length

/-- `D st i`: earlier experts of `W` that almost cover `i` on `[E i, π)`. -/
noncomputable def D (st : St ι) (i : ι) : Finset ι :=
  (st.W.erase i).filter fun j => key E j < key E i ∧
    L c j (E i) (top E t st.piv) - slack μ st ≤ L c i (E i) (top E t st.piv)

/-- `R st`: experts with at least `s` almost-coverers. -/
noncomputable def R (st : St ι) : Finset ι :=
  st.W.filter fun i => s ≤ (D c E t μ st i).card

/-- Candidates for the next pivot. -/
noncomputable def cand (st : St ι) : Finset ι := (st.W \ R c E t μ s st) ∩ F

open Classical in
/-- The next pivot: the latest candidate. -/
noncomputable def pivot (st : St ι) (h : (cand c E t μ s F st).Nonempty) : ι :=
  Classical.choose ((cand c E t μ s F st).exists_max_image (key E) h)

lemma pivot_mem (st : St ι) (h : (cand c E t μ s F st).Nonempty) :
    pivot c E t μ s F st h ∈ cand c E t μ s F st :=
  (Classical.choose_spec ((cand c E t μ s F st).exists_max_image (key E) h)).1

lemma pivot_max (st : St ι) (h : (cand c E t μ s F st).Nonempty) :
    ∀ x ∈ cand c E t μ s F st, key E x ≤ key E (pivot c E t μ s F st h) :=
  (Classical.choose_spec ((cand c E t μ s F st).exists_max_image (key E) h)).2

/-- Experts not earlier than the pivot. -/
noncomputable def O (st : St ι) (j : ι) : Finset ι :=
  (st.W \ R c E t μ s st).filter fun i => key E j ≤ key E i

/-- One step of the analysis. -/
noncomputable def next (st : St ι) : St ι :=
  if h : (cand c E t μ s F st).Nonempty then
    let j := pivot c E t μ s F st h
    { W := st.W \ (R c E t μ s st ∪ O c E t μ s st j ∪ D c E t μ st j), piv := j :: st.piv }
  else { W := ∅, piv := st.piv }

end

section
variable (c : ι → ℕ → ℝ) (E : ι → ℕ) (t : ℕ) (μ : ℝ) (s s' : ℕ) (F : Finset ι)

/-- Start of the next segment of a chain (or `t`). -/
def nextStart (t : ℕ) : List (ι × ℕ) → ℕ
  | [] => t
  | (_, b) :: _ => b

/-- Loss of a chain of segments `(f, a)`: expert `f` from `a` to the next start (or `t`). -/
def chainLoss : List (ι × ℕ) → ℝ
  | [] => 0
  | (f, a) :: rest => L c f a (nextStart t rest) + chainLoss rest

/-- An admissible chain for expert `i`: it starts at `E i`, uses experts of `F` that have entered by the
start of their segment, its later breakpoints are entry times of experts of `F`, and starts are nondecreasing
and at most `t`. -/
def Admissible (i : ι) (ch : List (ι × ℕ)) : Prop :=
  ch.head?.map Prod.snd = some (E i) ∧
  (∀ x ∈ ch, x.1 ∈ F ∧ E x.1 ≤ x.2 ∧ x.2 ≤ t) ∧
  List.IsChain (fun x y : ι × ℕ => x.2 ≤ y.2) ch ∧
  (∀ x ∈ ch.tail, ∃ f ∈ F, E f = x.2)

/-- `i` is covered by `F` (with margin `μ`) through some admissible chain. -/
def CoveredBy (i : ι) : Prop :=
  ∃ ch, Admissible E t F i ch ∧ chainLoss c t ch - μ ≤ L c i (E i) t

lemma chainLoss_map_piv (piv : List ι) :
    chainLoss c t (piv.map fun p => (p, E p)) = pivChain c E t piv := by
  induction piv with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.map_cons, chainLoss, pivChain, ih]
    congr 1
    cases rest <;> rfl

lemma L_add {i : ι} {a b d : ℕ} (h1 : a ≤ b) (h2 : b ≤ d) :
    L c i a b + L c i b d = L c i a d := by
  unfold L; exact Finset.sum_Ico_consecutive _ h1 h2

lemma L_nonneg (hc : ∀ i e, 0 ≤ c i e) (i : ι) (a b : ℕ) : 0 ≤ L c i a b :=
  Finset.sum_nonneg fun e _ => hc i e

lemma L_le (hc : ∀ i e, c i e ≤ 1) (i : ι) (a b : ℕ) : L c i a b ≤ (b - a : ℕ) := by
  unfold L
  calc ∑ e ∈ Ico a b, c i e ≤ ∑ _e ∈ Ico a b, (1 : ℝ) := Finset.sum_le_sum fun e _ => hc i e
    _ = (b - a : ℕ) := by simp

/-- The analysis invariant at a state. -/
structure Inv (Q : Finset ι) (st : St ι) : Prop where
  sub : st.W ⊆ Q
  pivF : ∀ p ∈ st.piv, p ∈ F
  pivQ : ∀ p ∈ st.piv, p ∈ Q
  sorted : List.IsChain (fun a b => key E a < key E b) st.piv
  before : ∀ i ∈ st.W, ∀ p ∈ st.piv.head?, key E i < key E p
  bound : ∀ i ∈ st.W,
    pivChain c E t st.piv + μ * (2 ^ st.piv.length - 1) ≤ L c i (top E t st.piv) t

end

section
variable {c : ι → ℕ → ℝ} {E : ι → ℕ} {t : ℕ} {μ : ℝ} {s s' : ℕ} {F : Finset ι}

lemma inv_init (Q : Finset ι) : Inv c E t μ F Q ⟨Q, []⟩ where
  sub := subset_refl _
  pivF := by simp
  pivQ := by simp
  sorted := List.IsChain.nil
  before := by simp
  bound := by intro i _; simp [pivChain, top, L]

lemma E_le_top {Q : Finset ι} (hQ : ∀ i ∈ Q, E i ≤ t) {st : St ι}
    (hI : Inv c E t μ F Q st) {i : ι} (hi : i ∈ st.W) : E i ≤ top E t st.piv := by
  cases h : st.piv with
  | nil => simpa [top] using hQ i (hI.sub hi)
  | cons p rest =>
    have := hI.before i hi p (by simp [h])
    simpa [top] using E_le_of_key_lt this

lemma top_le {Q : Finset ι} (hQ : ∀ i ∈ Q, E i ≤ t) {st : St ι}
    (hI : Inv c E t μ F Q st) : top E t st.piv ≤ t := by
  cases h : st.piv with
  | nil => simp [top]
  | cons p rest => simpa [top] using hQ p (hI.pivQ p (by simp [h]))

/-- The pivot chain as a list of segments is admissible-shaped: starts are nondecreasing. -/
lemma isChain_map_piv {piv : List ι} (h : List.IsChain (fun a b => key E a < key E b) piv) :
    List.IsChain (fun x y : ι × ℕ => x.2 ≤ y.2) (piv.map fun p => (p, E p)) := by
  induction piv with
  | nil => exact List.IsChain.nil
  | cons p rest ih =>
    cases rest with
    | nil => exact List.isChain_singleton _
    | cons q rest' =>
      rw [List.isChain_cons_cons] at h
      simp only [List.map_cons]
      rw [List.isChain_cons_cons]
      exact ⟨show E p ≤ E q from E_le_of_key_lt (E := E) h.1, by simpa using ih h.2⟩

/-- Case 1: an expert of `R` with an almost-coverer in `F` is covered. -/
lemma coveredBy_of_mem_D {Q : Finset ι} (hQ : ∀ i ∈ Q, E i ≤ t) {st : St ι}
    (hI : Inv c E t μ F Q st) {i j : ι} (hi : i ∈ st.W) (hj : j ∈ D c E t μ st i) (hjF : j ∈ F) :
    CoveredBy c E t μ F i := by
  simp only [D, Finset.mem_filter, Finset.mem_erase] at hj
  obtain ⟨⟨_, hjW⟩, hkey, hL⟩ := hj
  refine ⟨(j, E i) :: st.piv.map fun p => (p, E p), ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · simp
  · intro x hx
    simp only [List.mem_cons, List.mem_map] at hx
    rcases hx with rfl | ⟨p, hp, rfl⟩
    · exact ⟨hjF, E_le_of_key_lt hkey, hQ i (hI.sub hi)⟩
    · exact ⟨hI.pivF p hp, le_rfl, hQ p (hI.pivQ p hp)⟩
  · cases h : st.piv with
    | nil => exact List.isChain_singleton _
    | cons p rest =>
      simp only [List.map_cons]
      rw [List.isChain_cons_cons]
      refine ⟨?_, ?_⟩
      · exact show E i ≤ E p from E_le_of_key_lt (E := E) (hI.before i hi p (by simp [h]))
      · have := isChain_map_piv (E := E) (h ▸ hI.sorted)
        simpa using this
  · intro x hx
    simp only [List.tail_cons, List.mem_map] at hx
    obtain ⟨p, hp, rfl⟩ := hx
    exact ⟨p, hI.pivF p hp, rfl⟩
  · -- the loss inequality
    have hsplit := L_add c (i := i) (E_le_top hQ hI hi) (top_le hQ hI)
    have hb := hI.bound i hi
    have hcl : chainLoss c t ((j, E i) :: st.piv.map fun p => (p, E p)) =
        L c j (E i) (top E t st.piv) + pivChain c E t st.piv := by
      simp only [chainLoss]
      rw [chainLoss_map_piv]
      congr 2
      cases st.piv <;> rfl
    rw [hcl]
    simp only [slack] at hL
    have h2 : (0 : ℝ) ≤ 2 ^ st.piv.length := by positivity
    nlinarith

end

section
variable {c : ι → ℕ → ℝ} {E : ι → ℕ} {t : ℕ} {μ : ℝ} {s s' : ℕ} {F : Finset ι}

lemma next_eq {st : St ι} (h : (cand c E t μ s F st).Nonempty) :
    next c E t μ s F st =
      { W := st.W \ (R c E t μ s st ∪ O c E t μ s st (pivot c E t μ s F st h) ∪
          D c E t μ st (pivot c E t μ s F st h)),
        piv := pivot c E t μ s F st h :: st.piv } := by
  simp [next, h]

lemma next_inv {Q : Finset ι} (hQ : ∀ i ∈ Q, E i ≤ t) {st : St ι}
    (hI : Inv c E t μ F Q st) (h : (cand c E t μ s F st).Nonempty) :
    Inv c E t μ F Q (next c E t μ s F st) := by
  rw [next_eq h]
  set j := pivot c E t μ s F st h with hjdef
  have hjc := pivot_mem c E t μ s F st h
  rw [← hjdef] at hjc
  simp only [cand, Finset.mem_inter, Finset.mem_sdiff] at hjc
  obtain ⟨⟨hjW, hjR⟩, hjF⟩ := hjc
  -- facts about remaining experts
  have hrem : ∀ i ∈ st.W \ (R c E t μ s st ∪ O c E t μ s st j ∪ D c E t μ st j),
      i ∈ st.W ∧ key E i < key E j ∧
        L c j (E j) (top E t st.piv) + slack μ st < L c i (E j) (top E t st.piv) := by
    intro i hi
    simp only [Finset.mem_sdiff, Finset.mem_union, not_or] at hi
    obtain ⟨hiW, ⟨hiR, hiO⟩, hiD⟩ := hi
    have hlt : key E i < key E j := by
      by_contra hge
      push Not at hge
      exact hiO (by simp [O, hiW, hiR, hge])
    have hne : i ≠ j := fun h => (lt_irrefl _ (h ▸ hlt))
    refine ⟨hiW, hlt, ?_⟩
    by_contra hle
    push Not at hle
    apply hiD
    simp only [D, Finset.mem_filter, Finset.mem_erase]
    exact ⟨⟨hne, hiW⟩, hlt, by linarith⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun i hi => hI.sub (Finset.mem_sdiff.1 hi).1
  · intro p hp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact hjF
    · exact hI.pivF p hp
  · intro p hp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact hI.sub hjW
    · exact hI.pivQ p hp
  · cases hp : st.piv with
    | nil => exact List.isChain_singleton _
    | cons p rest =>
      rw [List.isChain_cons_cons]
      exact ⟨hI.before j hjW p (by simp [hp]), hp ▸ hI.sorted⟩
  · intro i hi p hp
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hp
    subst hp
    exact (hrem i hi).2.1
  · intro i hi
    obtain ⟨hiW, hlt, hgap⟩ := hrem i hi
    have hb := hI.bound i hiW
    have hEj : E j ≤ top E t st.piv := E_le_top hQ hI hjW
    have hsplit := L_add c (i := i) hEj (top_le hQ hI)
    have e1 : pivChain c E t (j :: st.piv) =
        L c j (E j) (top E t st.piv) + pivChain c E t st.piv := rfl
    have e2 : top E t (j :: st.piv) = E j := rfl
    simp only [slack] at hgap
    show pivChain c E t (j :: st.piv) + μ * (2 ^ (j :: st.piv).length - 1) ≤
      L c i (top E t (j :: st.piv)) t
    rw [e1, e2, List.length_cons, ← hsplit]
    have : (2 : ℝ) ^ (st.piv.length + 1) - 1 = 2 ^ st.piv.length + (2 ^ st.piv.length - 1) := by
      ring
    rw [this]
    linarith

/-- `D st j` has fewer than `s` elements when `j ∉ R`. -/
lemma card_D_lt {st : St ι} {j : ι} (hjW : j ∈ st.W) (hjR : j ∉ R c E t μ s st) :
    (D c E t μ st j).card < s := by
  simp only [R, Finset.mem_filter, not_and, not_le] at hjR
  exact hjR hjW

/-- Good sampling at a state: the two sampling events used in Peng–Rubinstein's proof (every expert
of `R` has an almost-coverer in `F`, and some candidate of `(W \ R) ∩ F` has at most `s'` experts of
`W \ R` at or after it). That a random filter satisfies this with high probability is NOT proved
here. -/
def Good (st : St ι) : Prop :=
  (∀ i ∈ R c E t μ s st, ((D c E t μ st i) ∩ F).Nonempty) ∧
  (s' ≤ (st.W \ R c E t μ s st).card →
    ∃ x ∈ (st.W \ R c E t μ s st) ∩ F,
      ((st.W \ R c E t μ s st).filter fun y => key E x ≤ key E y).card ≤ s')

lemma cand_nonempty_of_good {st : St ι} (hG : Good (c := c) (E := E) (t := t) (μ := μ) (s := s)
    (s' := s') (F := F) st) (hcard : s' ≤ (st.W \ R c E t μ s st).card) :
    (cand c E t μ s F st).Nonempty := by
  obtain ⟨x, hx, _⟩ := hG.2 hcard
  exact ⟨x, by simpa [cand] using hx⟩

lemma card_O_le {st : St ι} (hG : Good (c := c) (E := E) (t := t) (μ := μ) (s := s)
    (s' := s') (F := F) st) (hcard : s' ≤ (st.W \ R c E t μ s st).card)
    (h : (cand c E t μ s F st).Nonempty) :
    (O c E t μ s st (pivot c E t μ s F st h)).card ≤ s' := by
  obtain ⟨x, hx, hxc⟩ := hG.2 hcard
  have hxc' : x ∈ cand c E t μ s F st := by simpa [cand] using hx
  have hle := pivot_max c E t μ s F st h x hxc'
  refine le_trans (Finset.card_le_card ?_) hxc
  intro y hy
  simp only [O, Finset.mem_filter] at hy ⊢
  exact ⟨hy.1, le_trans hle hy.2⟩

lemma card_next_ge {st : St ι} (hG : Good (c := c) (E := E) (t := t) (μ := μ) (s := s)
    (s' := s') (F := F) st) (hcard : s' ≤ (st.W \ R c E t μ s st).card)
    (h : (cand c E t μ s F st).Nonempty) :
    st.W.card ≤ (next c E t μ s F st).W.card + (R c E t μ s st).card + s' + s := by
  rw [next_eq h]
  set j := pivot c E t μ s F st h with hjdef
  have hjc := pivot_mem c E t μ s F st h
  rw [← hjdef] at hjc
  simp only [cand, Finset.mem_inter, Finset.mem_sdiff] at hjc
  have hD := card_D_lt (c := c) (E := E) (t := t) (μ := μ) hjc.1.1 hjc.1.2
  have hO := card_O_le hG hcard h
  rw [← hjdef] at hO
  have h1 := Finset.card_le_card_sdiff_add_card (s := st.W)
    (t := R c E t μ s st ∪ O c E t μ s st j ∪ D c E t μ st j)
  have h2 := Finset.card_union_le (R c E t μ s st ∪ O c E t μ s st j) (D c E t μ st j)
  have h3 := Finset.card_union_le (R c E t μ s st) (O c E t μ s st j)
  dsimp only
  omega

end

section
variable {c : ι → ℕ → ℝ} {E : ι → ℕ} {t : ℕ} {μ : ℝ} {s s' : ℕ} {F : Finset ι}

/-- At a level where the slack exceeds `t`, at most `s` experts escape `R`. -/
lemma card_sdiff_R_le {Q : Finset ι} (hQ : ∀ i ∈ Q, E i ≤ t) (hc0 : ∀ i e, 0 ≤ c i e)
    (hc1 : ∀ i e, c i e ≤ 1) {st : St ι} (hI : Inv c E t μ F Q st)
    (ht : (t : ℝ) ≤ μ * 2 ^ st.piv.length) :
    (st.W \ R c E t μ s st).card ≤ s := by
  by_cases hne : (st.W \ R c E t μ s st).Nonempty
  · obtain ⟨m, hm, hmax⟩ := (st.W \ R c E t μ s st).exists_max_image (key E) hne
    have hmW : m ∈ st.W := (Finset.mem_sdiff.1 hm).1
    have hmR : m ∉ R c E t μ s st := (Finset.mem_sdiff.1 hm).2
    have hsub : (st.W \ R c E t μ s st).erase m ⊆ D c E t μ st m := by
      intro y hy
      rw [Finset.mem_erase] at hy
      obtain ⟨hym, hy⟩ := hy
      have hyW : y ∈ st.W := (Finset.mem_sdiff.1 hy).1
      have hlt : key E y < key E m :=
        lt_of_le_of_ne (hmax y hy) (fun h => hym (key_injective E h))
      simp only [D, Finset.mem_filter, Finset.mem_erase]
      refine ⟨⟨hym, hyW⟩, hlt, ?_⟩
      have h1 := L_le c hc1 y (E m) (top E t st.piv)
      have h2 := L_nonneg c hc0 m (E m) (top E t st.piv)
      have h3 : ((top E t st.piv - E m : ℕ) : ℝ) ≤ t := by
        have := top_le hQ hI
        exact_mod_cast (Nat.sub_le _ _).trans this
      simp only [slack]
      linarith
    have := Finset.card_le_card hsub
    have hD := card_D_lt (c := c) (E := E) (t := t) (μ := μ) (s := s) hmW hmR
    rw [Finset.card_erase_of_mem hm] at this
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne]; simp

/-- The analysis run: `k` steps from the whole pool. -/
noncomputable def run (Q : Finset ι) (k : ℕ) : St ι :=
  (next c E t μ s F)^[k] ⟨Q, []⟩

lemma run_succ (Q : Finset ι) (k : ℕ) :
    run (c := c) (E := E) (t := t) (μ := μ) (s := s) (F := F) Q (k + 1) =
      next c E t μ s F (run (c := c) (E := E) (t := t) (μ := μ) (s := s) (F := F) Q k) := by
  simp only [run, Function.iterate_succ_apply']

/-- The deterministic merge lemma: if sampling is good at every level up to `ρ`, then at some level
`k ≤ ρ` at least `a` experts are in `R`, and every one of them is covered by `F`. -/
theorem exists_level_covered {Q : Finset ι} (hQ : ∀ i ∈ Q, E i ≤ t) (hc0 : ∀ i e, 0 ≤ c i e)
    (hc1 : ∀ i e, c i e ≤ 1) (a ρ : ℕ) (ht : (t : ℝ) ≤ μ * 2 ^ ρ)
    (hsize : ρ * (a + s' + s) + a + s ≤ Q.card)
    (hGood : ∀ k ≤ ρ, Good (c := c) (E := E) (t := t) (μ := μ) (s := s) (s' := s') (F := F)
      (run (c := c) (E := E) (t := t) (μ := μ) (s := s) (F := F) Q k)) :
    ∃ k ≤ ρ, a ≤ (R c E t μ s (run (c := c) (E := E) (t := t) (μ := μ) (s := s) (F := F) Q k)).card ∧
      ∀ i ∈ R c E t μ s (run (c := c) (E := E) (t := t) (μ := μ) (s := s) (F := F) Q k),
        CoveredBy c E t μ F i := by
  set rn := run (c := c) (E := E) (t := t) (μ := μ) (s := s) (F := F) Q with hrn
  -- covering holds at every level where `Inv` and goodness hold
  have hcov : ∀ k, Inv c E t μ F Q (rn k) → Good (c := c) (E := E) (t := t) (μ := μ) (s := s)
      (s' := s') (F := F) (rn k) → ∀ i ∈ R c E t μ s (rn k), CoveredBy c E t μ F i := by
    intro k hI hG i hi
    obtain ⟨j, hj⟩ := hG.1 i hi
    rw [Finset.mem_inter] at hj
    exact coveredBy_of_mem_D hQ hI (Finset.mem_filter.1 hi).1 hj.1 hj.2
  by_contra hcon
  push Not at hcon
  -- if no level has `a` experts in `R`, the run proceeds with large `W`
  have key_ind : ∀ k ≤ ρ, Inv c E t μ F Q (rn k) ∧ (rn k).piv.length = k ∧
      Q.card ≤ (rn k).W.card + k * (a + s' + s) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨inv_init Q, rfl, ?_⟩
      simp [hrn, run]
    | succ k ih =>
      intro hk
      obtain ⟨hI, hlen, hcard⟩ := ih (by omega)
      have hG := hGood k (by omega)
      have hRlt : (R c E t μ s (rn k)).card < a := by
        by_contra hge
        push Not at hge
        obtain ⟨i, hiR, hicov⟩ := hcon k (by omega) hge
        exact hicov (hcov k hI hG i hiR)
      have hRsub : R c E t μ s (rn k) ⊆ (rn k).W := Finset.filter_subset _ _
      have hsd : s' ≤ ((rn k).W \ R c E t μ s (rn k)).card := by
        rw [Finset.card_sdiff_of_subset hRsub]
        have : k * (a + s' + s) + (a + s' + s) ≤ ρ * (a + s' + s) :=
          by nlinarith
        omega
      have hne := cand_nonempty_of_good hG hsd
      have hstep := card_next_ge hG hsd hne
      refine ⟨?_, ?_, ?_⟩
      · rw [hrn, run_succ]; exact next_inv hQ hI hne
      · rw [hrn, run_succ, next_eq hne]; simp [← hrn, hlen]
      · rw [hrn, run_succ, ← hrn]
        have : (k + 1) * (a + s' + s) = k * (a + s' + s) + (a + s' + s) := by ring
        omega
  obtain ⟨hI, hlen, hcard⟩ := key_ind ρ le_rfl
  have hfin := card_sdiff_R_le (s := s) hQ hc0 hc1 hI (by rw [hlen]; exact ht)
  have hRsub : R c E t μ s (rn ρ) ⊆ (rn ρ).W := Finset.filter_subset _ _
  rw [Finset.card_sdiff_of_subset hRsub] at hfin
  have hRge : a ≤ (R c E t μ s (rn ρ)).card := by omega
  obtain ⟨i, hiR, hicov⟩ := hcon ρ le_rfl hRge
  exact hicov (hcov ρ hI (hGood ρ le_rfl) i hiR)

/-- One step never adds experts. -/
lemma next_W_subset (st : St ι) : (next c E t μ s F st).W ⊆ st.W := by
  unfold next
  split_ifs
  · exact Finset.sdiff_subset
  · exact Finset.empty_subset _

/-- Every level of the run only contains experts of the pool `Q`. -/
lemma run_W_subset (Q : Finset ι) (k : ℕ) :
    (run (c := c) (E := E) (t := t) (μ := μ) (s := s) (F := F) Q k).W ⊆ Q := by
  induction k with
  | zero => simp [run]
  | succ k ih => rw [run_succ]; exact (next_W_subset _).trans ih

/-- The set `R` of every level of the run is a subset of the pool `Q`. -/
lemma R_run_subset (Q : Finset ι) (k : ℕ) :
    R c E t μ s (run (c := c) (E := E) (t := t) (μ := μ) (s := s) (F := F) Q k) ⊆ Q :=
  (Finset.filter_subset _ _).trans (run_W_subset Q k)

open Classical in
/-- The eviction rule of a filter step: the experts of `Q` outside the filter `F` that are covered by
`F`. (The merge step keeps `F` itself and every expert of `Q \ F` that is not covered.) -/
noncomputable def evicted (c : ι → ℕ → ℝ) (E : ι → ℕ) (t : ℕ) (μ : ℝ) (Q F : Finset ι) :
    Finset ι :=
  (Q \ F).filter fun i => CoveredBy c E t μ F i

/-- Consequence of `exists_level_covered` for the eviction rule `evicted`: under the same
hypotheses, a filter step evicts at least `a - |F|` experts of `Q \ F` (natural subtraction). -/
theorem card_evicted_ge {Q : Finset ι} (hQ : ∀ i ∈ Q, E i ≤ t) (hc0 : ∀ i e, 0 ≤ c i e)
    (hc1 : ∀ i e, c i e ≤ 1) (a ρ : ℕ) (ht : (t : ℝ) ≤ μ * 2 ^ ρ)
    (hsize : ρ * (a + s' + s) + a + s ≤ Q.card)
    (hGood : ∀ k ≤ ρ, Good (c := c) (E := E) (t := t) (μ := μ) (s := s) (s' := s') (F := F)
      (run (c := c) (E := E) (t := t) (μ := μ) (s := s) (F := F) Q k)) :
    a - F.card ≤ (evicted c E t μ Q F).card := by
  classical
  obtain ⟨k, -, hRa, hcov⟩ := exists_level_covered (s' := s') hQ hc0 hc1 a ρ ht hsize hGood
  set Rk := R c E t μ s (run (c := c) (E := E) (t := t) (μ := μ) (s := s) (F := F) Q k)
  have hRQ : Rk ⊆ Q := R_run_subset Q k
  have hsub : Rk \ F ⊆ evicted c E t μ Q F := by
    intro i hi
    rw [Finset.mem_sdiff] at hi
    simp only [evicted, Finset.mem_filter, Finset.mem_sdiff]
    exact ⟨⟨hRQ hi.1, hi.2⟩, hcov i hi.1⟩
  have h1 := Finset.card_le_card hsub
  have h2 : Rk.card ≤ (Rk \ F).card + F.card := by
    have := Finset.card_le_card_sdiff_add_card (s := Rk) (t := F)
    omega
  omega

end

end Pool.P0031
