import Pool.P0163.MultiSlot
import Pool.P0105.FOConc

/-!
# Multiplicity layouts: thread-dependent probe rates as slot counts (P0150's open step N1, concrete layouts)

A member `x` observed with probability `m a x / s` at unit `a` holds `m a x` consecutive slots out of `s`.

* `blockAt m l k`: the occupant of position `k` when the list `l` is laid out in blocks of `m x` slots.
* `card_blockAt`: on a duplicate-free list that fits (`Σ m ≤ N`), `x` holds exactly `m x` positions below `N` if it is
  in the list, none otherwise.
* `mOcc`, `mSort`, `mLast`: the entry-order and copy-last multiplicity layouts.
* `mcompat_sort_last`: when the members fit, the two layouts are multi-compatible (P0163's `MCompat`).
-/

namespace Pool.P0178

open Finset

section Block

variable {ι : Type*} [DecidableEq ι]

/-- The occupant of position `k` when `l` is laid out in consecutive blocks of `m x` slots. -/
def blockAt (m : ι → ℕ) : List ι → ℕ → Option ι
  | [], _ => none
  | x :: l, k => if k < m x then some x else blockAt m l (k - m x)

theorem blockAt_cons_lt (m : ι → ℕ) (x : ι) (l : List ι) {k : ℕ} (hk : k < m x) :
    blockAt m (x :: l) k = some x := by
  simp [blockAt, hk]

theorem blockAt_cons_add (m : ι → ℕ) (x : ι) (l : List ι) (k : ℕ) :
    blockAt m (x :: l) (m x + k) = blockAt m l k := by
  simp [blockAt]

/-- An occupant of a block layout is in the list. -/
theorem mem_of_blockAt (m : ι → ℕ) : ∀ (l : List ι) (k : ℕ) (x : ι), blockAt m l k = some x → x ∈ l
  | [], _, _, h => by simp [blockAt] at h
  | y :: l, k, x, h => by
    unfold blockAt at h
    split_ifs at h with hk
    · cases h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_of_blockAt m l _ x h)

/-- **Slot counts of a block layout.** On a duplicate-free list whose blocks fit below `N`, `x` occupies `m x`
positions below `N` if `x ∈ l`, and none otherwise. -/
theorem card_blockAt (m : ι → ℕ) : ∀ (l : List ι), l.Nodup → ∀ (N : ℕ), (l.map m).sum ≤ N → ∀ x : ι,
    ((range N).filter (fun k => blockAt m l k = some x)).card = if x ∈ l then m x else 0
  | [], _, N, _, x => by simp [blockAt]
  | y :: l, hnd, N, hN, x => by
    have hy : y ∉ l := (List.nodup_cons.1 hnd).1
    have hl : l.Nodup := (List.nodup_cons.1 hnd).2
    simp only [List.map_cons, List.sum_cons] at hN
    obtain ⟨N', rfl⟩ : ∃ N', N = m y + N' := ⟨N - m y, by omega⟩
    have ih := card_blockAt m l hl N' (by omega) x
    rw [Finset.card_filter, Finset.sum_range_add] at *
    simp only [blockAt_cons_add]
    rw [ih]
    have h1 : ∑ k ∈ range (m y), (if blockAt m (y :: l) k = some x then 1 else 0) = if x = y then m y else 0 := by
      have : ∀ k ∈ range (m y), (if blockAt m (y :: l) k = some x then 1 else 0) = if x = y then 1 else 0 := by
        intro k hk
        rw [blockAt_cons_lt m y l (Finset.mem_range.1 hk)]
        by_cases hxy : x = y
        · subst hxy; simp
        · simp [Ne.symm hxy, hxy]
      rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range]
      split_ifs <;> simp
    rw [h1]
    by_cases hxy : x = y
    · subst hxy; simp [hy]
    · simp [hxy]

/-- The block layout as a slot layout on `Fin s`. -/
def mOcc (s : ℕ) (m : ι → ℕ) (l : List ι) (y : Fin s) : Option ι := blockAt m l y.1

/-- Slot counts of `mOcc`. -/
theorem card_mOcc (s : ℕ) (m : ι → ℕ) (l : List ι) (hl : l.Nodup) (hfit : (l.map m).sum ≤ s) (x : ι) :
    (univ.filter (fun y : Fin s => mOcc s m l y = some x)).card = if x ∈ l then m x else 0 := by
  rw [← card_blockAt m l hl s hfit x, Finset.card_filter, Finset.card_filter]
  exact Fin.sum_univ_eq_sum_range (fun k => if blockAt m l k = some x then 1 else 0) s

end Block

section Layouts

variable {ι : Type*} [LinearOrder ι] [Fintype ι] (s : ℕ)

/-- **Entry-order multiplicity layout** at unit `a`: members in entry order, member `x` holding `m a x` slots. -/
def mSort (m : ℕ → ι → ℕ) (a : ℕ) (V : Finset ι) : Fin s → Option ι := mOcc s (m a) (V.sort (· ≤ ·))

/-- **Copy-last multiplicity layout** at unit `a`: the members other than `c` in entry order, then `c`. -/
def mLast (m : ℕ → ι → ℕ) (c : ι) (a : ℕ) (V : Finset ι) : Fin s → Option ι :=
  mOcc s (m a) (Pool.P0105.lastList c V)

/-- The members fit: their multiplicities sum to at most `s`. -/
def MFits (m : ℕ → ι → ℕ) (a : ℕ) (V : Finset ι) : Prop := ∑ x ∈ V, m a x ≤ s

theorem sum_map_sort (f : ι → ℕ) (V : Finset ι) : ((V.sort (· ≤ ·)).map f).sum = ∑ x ∈ V, f x := by
  have h := List.sum_toFinset f (Finset.sort_nodup V (r := (· ≤ ·)))
  rw [Finset.sort_toFinset] at h
  exact h.symm

theorem sum_map_lastList (f : ι → ℕ) (c : ι) (V : Finset ι) :
    ((Pool.P0105.lastList c V).map f).sum = ∑ x ∈ V, f x := by
  have h := List.sum_toFinset f (Pool.P0105.lastList_nodup c V)
  rw [Pool.P0105.lastList_toFinset] at h
  exact h.symm

/-- **Entry order and copy last are multi-compatible when the members fit.** -/
theorem mcompat_sort_last (m : ℕ → ι → ℕ) (c : ι) (a : ℕ) (V : Finset ι) (hV : MFits s m a V) :
    Pool.P0163.MCompat (mSort s m a V) (mLast s m c a V) := by
  refine Pool.P0163.mcompat_of_some _ _ fun x => ?_
  have h12 : x ∈ V.sort (· ≤ ·) ↔ x ∈ Pool.P0105.lastList c V := by
    rw [Finset.mem_sort, ← List.mem_toFinset, Pool.P0105.lastList_toFinset]
  have e := (card_mOcc s (m a) _ (Finset.sort_nodup V (r := (· ≤ ·))) (by rw [sum_map_sort]; exact hV) x).trans
    ((if_congr h12 rfl rfl).trans
      (card_mOcc s (m a) _ (Pool.P0105.lastList_nodup c V) (by rw [sum_map_lastList]; exact hV) x).symm)
  unfold mSort mLast
  convert e using 3

end Layouts

section Append

variable {ι : Type*} [DecidableEq ι]

/-- Positions past the blocks are empty. -/
theorem blockAt_ge (m : ι → ℕ) : ∀ (l : List ι) (k : ℕ), (l.map m).sum ≤ k → blockAt m l k = none
  | [], _, _ => rfl
  | y :: l, k, h => by
    simp only [List.map_cons, List.sum_cons] at h
    unfold blockAt
    rw [if_neg (by omega)]
    exact blockAt_ge m l _ (by omega)

/-- Blocks of a concatenation. -/
theorem blockAt_append (m : ι → ℕ) : ∀ (l₁ l₂ : List ι) (k : ℕ),
    blockAt m (l₁ ++ l₂) k = if k < (l₁.map m).sum then blockAt m l₁ k else blockAt m l₂ (k - (l₁.map m).sum)
  | [], l₂, k => by simp [blockAt]
  | y :: l₁, l₂, k => by
    simp only [List.cons_append, List.map_cons, List.sum_cons]
    have ih := blockAt_append m l₁ l₂ (k - m y)
    by_cases hk : k < m y
    · simp only [blockAt, hk, if_true]
      rw [if_pos (by omega)]
    · simp only [blockAt, hk, if_false]
      rw [ih]
      by_cases h2 : k - m y < (l₁.map m).sum
      · rw [if_pos h2, if_pos (by omega)]
      · rw [if_neg h2, if_neg (by omega)]
        congr 1; omega

/-- Appending occupants other than `x` does not change where `x` sits. -/
theorem blockAt_append_some (m : ι → ℕ) (l₁ l₂ : List ι) (k : ℕ) {x : ι} (hx : x ∉ l₂) :
    blockAt m (l₁ ++ l₂) k = some x ↔ blockAt m l₁ k = some x := by
  rw [blockAt_append]
  split_ifs with h
  · exact Iff.rfl
  · rw [blockAt_ge m l₁ k (by omega)]
    constructor
    · intro h'; exact absurd (mem_of_blockAt m l₂ _ x h') hx
    · intro h'; cases h'

end Append

section Erase

variable {ι : Type*} [LinearOrder ι] [Fintype ι] (s : ℕ) (m : ℕ → ι → ℕ)

/-- **Copy last, other occupants**: for `x ≠ c`, the slots of `x` in the copy-last layout do not depend on whether
`c` is a member. -/
theorem mLast_erase (c : ι) (a : ℕ) (V : Finset ι) (y : Fin s) {x : ι} (hx : x ≠ c) :
    mLast s m c a V y = some x ↔ mLast s m c a (V.erase c) y = some x := by
  unfold mLast mOcc Pool.P0105.lastList
  rw [Finset.erase_idem, if_neg (Finset.notMem_erase c V), List.append_nil]
  refine blockAt_append_some (m a) _ _ y.1 ?_
  split_ifs <;> simp [hx]

/-- Without the copy, copy last is entry order. -/
theorem mLast_of_not_mem {c : ι} {V : Finset ι} (hc : c ∉ V) (a : ℕ) : mLast s m c a V = mSort s m a V := by
  unfold mLast mSort Pool.P0105.lastList
  rw [Finset.erase_eq_of_notMem hc, if_neg hc, List.append_nil]

end Erase

section Cap

variable {ι : Type*} [LinearOrder ι] [Fintype ι] (s : ℕ) (m : ℕ → ι → ℕ)

open Classical in
/-- A layout capped to fitting member sets (nothing observed otherwise). -/
noncomputable def capM (occ : ℕ → Finset ι → Fin s → Option ι) (a : ℕ) (V : Finset ι) (y : Fin s) : Option ι :=
  if MFits s m a V then occ a V y else none

/-- The capped entry-order and copy-last layouts are multi-compatible at every member set. -/
theorem mcompat_cap (c : ι) (a : ℕ) (V : Finset ι) :
    Pool.P0163.MCompat (capM s m (mSort s m) a V) (capM s m (mLast s m c) a V) := by
  by_cases hV : MFits s m a V
  · have e1 : capM s m (mSort s m) a V = mSort s m a V := by funext y; simp [capM, hV]
    have e2 : capM s m (mLast s m c) a V = mLast s m c a V := by funext y; simp [capM, hV]
    rw [e1, e2]; exact mcompat_sort_last s m c a V hV
  · have e1 : capM s m (mSort s m) a V = fun _ => none := by funext y; simp [capM, hV]
    have e2 : capM s m (mLast s m c) a V = fun _ => none := by funext y; simp [capM, hV]
    rw [e1, e2]; intro o; rfl

end Cap

end Pool.P0178
