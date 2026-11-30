import Pool.P0065.Threads

/-!
# Thread-level certificates for P0065's threaded pool process (the P0061 analogue for threads)

P0065 proves the merge-level certificate (`covered_of_removed_mergeUpTo`) and leaves the thread-level corollary open
("the filters were present since their entry"). This file proves it.

* `UP S f`: `f` is in some sub-pool of some thread. `spT … a`: the pools during unit `a` (after inheritance and
  sampling).
* `up_inherit`, `up_start`, `up_tpools_succ`: inheritance only moves copies, sampling only adds copies entering now,
  merges only remove copies.
* `up_interval`: a copy present during unit `a` was present during every unit from its entry to `a`.
* `cover_of_removed`: a copy present during unit `x` and in no pool at boundary `x + 1` was covered (P0030
  `Covered`, time `x + 1`) by a filter set of copies present during unit `x`, not containing it.
* `actual_chain`: hence a covering chain whose members are present during every unit from their entry to `x`.
* `forced_chain`: the same for the comparator copy forced in as a never-filter copy (P0065 `forceS`/`forceF`) when it
  is not sampled in the actual run, with the members' presence transferred to the **actual** run
  (P0065 `forced_erase_start`).
-/

open Finset Pool.P0030 Pool.P0034 Pool.P0042 Pool.P0052 Pool.P0065

namespace Pool.P0077

variable {ι : Type*} [LinearOrder ι] [Fintype ι] {E : ι → ℕ} {thr0 : ι → ℕ} {C : ι → ℕ → ℝ} {θ : ℝ}
  {R K D Lv : ℕ} {Bt : ℕ → ℕ} {lev : ℕ → ℕ → ℕ}

/-- Membership in some sub-pool of some thread. -/
def UP (S : ℕ → ℕ → Finset ι) (f : ι) : Prop := ∃ r ℓ, f ∈ S r ℓ

variable (E thr0 C θ R K D Lv Bt lev) in
/-- The pools during unit `a` (after inheritance and sampling). -/
noncomputable abbrev spT (ωs : ι → Bool) (φ : ℕ → ℕ → ℕ → Fin K → ι → Bool) (a : ℕ) : ℕ → ℕ → Finset ι :=
  startPools E thr0 D Lv Bt ωs a (tpools E thr0 C θ R K D Lv Bt lev ωs φ a)

theorem up_inherit {a : ℕ} {P : ℕ → ℕ → Finset ι} {f : ι} (h : UP (inherit D Lv Bt a P) f) : UP P f := by
  obtain ⟨r, ℓ, h⟩ := h
  unfold inherit at h
  split_ifs at h with h1 h2 h3
  · exact ⟨r, ℓ, h⟩
  · rcases mem_union.1 h with h4 | h4
    · exact ⟨r, 0, h4⟩
    · simp only [mem_biUnion, mem_Ioo, mem_range] at h4
      obtain ⟨r', -, ℓ', -, h5⟩ := h4
      exact ⟨r', ℓ', h5⟩
  · exact ⟨r, ℓ, h⟩
  · simp at h

/-- A copy in the pools during unit `a` that did not enter at `a` was in the pools at the boundary `a`. -/
theorem up_start {ωs : ι → Bool} {a : ℕ} {P : ℕ → ℕ → Finset ι} {f : ι}
    (h : UP (startPools E thr0 D Lv Bt ωs a P) f) (hf : E f ≠ a) : UP P f := by
  obtain ⟨r, ℓ, h⟩ := h
  unfold startPools sample at h
  split_ifs at h with h1
  · rcases mem_union.1 h with h2 | h2
    · exact up_inherit ⟨r, 0, h2⟩
    · simp [newAtT] at h2; exact absurd h2.1 hf
  · exact up_inherit ⟨r, ℓ, h⟩

/-- Pools at boundary `a + 1` come from the pools during unit `a`. -/
theorem up_tpools_succ {ωs : ι → Bool} {φ : ℕ → ℕ → ℕ → Fin K → ι → Bool} {a : ℕ} {f : ι}
    (h : UP (tpools E thr0 C θ R K D Lv Bt lev ωs φ (a + 1)) f) :
    UP (spT E thr0 C θ R K D Lv Bt lev ωs φ a) f := by
  obtain ⟨r, ℓ, h⟩ := h
  simp only [tpools] at h
  split_ifs at h with h1
  · obtain ⟨⟨j, hj⟩, -⟩ := mem_mergeUpTo (E := E) (C := C) (θ := θ) (R := R) (K := K) _ _ ℓ f h
    exact ⟨r, j, hj⟩
  · exact ⟨r, ℓ, h⟩

/-- **Presence interval (threads).** A copy in the pools during unit `a` was in the pools during every unit from
its entry to `a`. -/
theorem up_interval {ωs : ι → Bool} {φ : ℕ → ℕ → ℕ → Fin K → ι → Bool} {f : ι} :
    ∀ (d a : ℕ), a - E f = d → UP (spT E thr0 C θ R K D Lv Bt lev ωs φ a) f →
      ∀ u, E f ≤ u → u ≤ a → UP (spT E thr0 C θ R K D Lv Bt lev ωs φ u) f := by
  intro d
  induction d with
  | zero =>
    intro a hd h u hu hua
    have : u = a := by omega
    subst this; exact h
  | succ d ih =>
    intro a hd h u hu hua
    rcases eq_or_lt_of_le hua with hua | hua
    · subst hua; exact h
    · obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
      exact ih a' (by omega) (up_tpools_succ (up_start h (by omega))) u hu (by omega)

/-- **Removal certificate (threads).** A copy in the pools during unit `x` and in no pool at the boundary `x + 1`
was covered at time `x + 1` by a filter set of copies of the pools during unit `x`, not containing it. -/
theorem cover_of_removed {ωs : ι → Bool} {φ : ℕ → ℕ → ℕ → Fin K → ι → Bool} {x : ℕ} {c : ι}
    (hin : UP (spT E thr0 C θ R K D Lv Bt lev ωs φ x) c)
    (hout : ¬ UP (tpools E thr0 C θ R K D Lv Bt lev ωs φ (x + 1)) c) :
    ∃ F : Finset ι, (∀ f ∈ F, UP (spT E thr0 C θ R K D Lv Bt lev ωs φ x) f) ∧ c ∉ F ∧
      Covered E C (x + 1) θ F c R := by
  obtain ⟨r, ℓ, hc⟩ := hin
  by_cases hm : Bt r ∣ x + 1
  · have hr : ∀ j, c ∉ mergeUpTo E C θ R K (φ r) x (lev r x) (spT E thr0 C θ R K D Lv Bt lev ωs φ x r) j := by
      intro j hj; apply hout; refine ⟨r, j, ?_⟩
      simp only [tpools, if_pos hm]; exact hj
    obtain ⟨Q', hQ', y, -, hcF, hcov⟩ := covered_of_removed_mergeUpTo (lev r x) _ ⟨ℓ, hc⟩ hr
    refine ⟨Fof Q' y, fun f hf => ?_, hcF, hcov⟩
    obtain ⟨j, hj⟩ := hQ' f (mem_filter.1 hf).1
    exact ⟨r, j, hj⟩
  · exfalso; apply hout; refine ⟨r, ℓ, ?_⟩
    simp only [tpools, if_neg hm]; exact hc

/-- **Thread certificate in the actual run, via the forced run.** If the comparator copy `c` (not sampled in the
actual run) is forced in as a never-filter copy, is present during unit `x` and removed at `x + 1` in the forced run,
then there is a chain of copies, all present in the **actual** run during every unit from their entry to `x`,
covering `c` at time `x + 1` with margin `θ`. -/
theorem forced_chain {ωs : ι → Bool} {c : ι} (hcs : ωs c = false) {φ : ℕ → ℕ → ℕ → Fin K → ι → Bool} {x : ℕ}
    (hin : UP (spT E thr0 C θ R K D Lv Bt lev (forceS ωs c) (forceF K φ c) x) c)
    (hout : ¬ UP (tpools E thr0 C θ R K D Lv Bt lev (forceS ωs c) (forceF K φ c) (x + 1)) c) :
    ∃ ch : List ι, ch.length ≤ R ∧ ChainOK E (x + 1) ch (E c) ∧
      pieceSum E C (x + 1) ch (E c) - θ ≤ Lint C c (E c) (x + 1) ∧
      ∀ f ∈ ch, ∀ u, E f ≤ u → u ≤ x → UP (spT E thr0 C θ R K D Lv Bt lev ωs φ u) f := by
  classical
  obtain ⟨F, hF, hcF, ch, hl, hchF, hok, hcov⟩ := cover_of_removed hin hout
  refine ⟨ch, hl, hok, hcov, fun f hf u hfu hux => ?_⟩
  have hfc : f ≠ c := fun h => hcF (h ▸ hchF f hf)
  obtain ⟨r, ℓ, h⟩ := up_interval (x - E f) x rfl (hF f (hchF f hf)) u hfu hux
  refine ⟨r, ℓ, ?_⟩
  have he := forced_erase_start (E := E) (thr0 := thr0) (C := C) (θ := θ) (R := R) (D := D) (Lv := Lv) (Bt := Bt)
    (lev := lev) hcs φ u r ℓ
  show f ∈ startPools E thr0 D Lv Bt ωs u (tpools E thr0 C θ R K D Lv Bt lev ωs φ u) r ℓ
  rw [← he]
  exact mem_erase.2 ⟨hfc, h⟩

/-- **Thread certificate in the actual run** (for a copy that is actually in the pools): a chain of copies present
during every unit from their entry to `x` covers it at time `x + 1`. -/
theorem actual_chain {ωs : ι → Bool} {φ : ℕ → ℕ → ℕ → Fin K → ι → Bool} {x : ℕ} {c : ι}
    (hin : UP (spT E thr0 C θ R K D Lv Bt lev ωs φ x) c)
    (hout : ¬ UP (tpools E thr0 C θ R K D Lv Bt lev ωs φ (x + 1)) c) :
    ∃ ch : List ι, ch.length ≤ R ∧ ChainOK E (x + 1) ch (E c) ∧
      pieceSum E C (x + 1) ch (E c) - θ ≤ Lint C c (E c) (x + 1) ∧ (∀ f ∈ ch, f ≠ c) ∧
      ∀ f ∈ ch, ∀ u, E f ≤ u → u ≤ x → UP (spT E thr0 C θ R K D Lv Bt lev ωs φ u) f := by
  obtain ⟨F, hF, hcF, ch, hl, hchF, hok, hcov⟩ := cover_of_removed hin hout
  exact ⟨ch, hl, hok, hcov, fun f hf h => hcF (h ▸ hchF f hf),
    fun f hf u hfu hux => up_interval (x - E f) x rfl (hF f (hchF f hf)) u hfu hux⟩

end Pool.P0077
