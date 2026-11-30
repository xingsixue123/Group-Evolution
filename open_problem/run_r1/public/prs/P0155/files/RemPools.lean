import Pool.P0109.GoodFO

/-!
# Threaded pools with removals between merges

P0065's threaded process, with one more step in every unit: after inheritance and sampling, the start pools are
trimmed to the copies with `keep a c = true` (`trim`). Threads whose epoch ends merge the trimmed pools; the others
keep them. This is the pool skeleton of a process that evicts copies at every unit, such as P0136's rule (b″).

* `tpoolsR`, `tpoolsR_true` (no removals: P0065's `tpools`), `tpoolsR_ok` (P0065's location invariant),
  `tpoolsR_congr` (filter bits and removals of units `< a` only), `tpoolsR_congrC` (cover data up to `a` only).
* `GoodRunR` (P0073's `GoodRunT` on the trimmed merge inputs) and **`tpoolsR_card_le`**: P0073's pool sizes on good
  runs (removals only shrink the merge inputs).
* `mergeInR`, `iterInR`, `iterInR_local`, `iterInR_congr`, `E_le_of_mem_iterInR`, `goodRunR_of_noBad`.
* **`iter_slot_le_R`** and **`prob_not_goodRunR`**: on P0073's coin array, for cover data `Cω ω` and removals `kω ω`
  that may depend on the coins but not on a merge iteration's own filter bits (`hCloc`: data up to time `a + 1`;
  `hKloc`: removals of units `≤ a`), the run fails `GoodRunR` with probability at most
  `NE·D·δs + NE·D·(Lt+1)·K·delta`, P0073/P0109's bound.
-/

namespace Pool.P0155

open Finset Pool.P0065 Pool.P0052 Pool.P0042 Pool.P0034 Pool.P0030 Pool.P0046 Pool.P0073

section Def

variable {ι : Type*} [LinearOrder ι] [Fintype ι] (E thr0 : ι → ℕ) (C : ι → ℕ → ℝ) (θ : ℝ)
  (R K D Lv : ℕ) (Bt : ℕ → ℕ) (lev : ℕ → ℕ → ℕ)

/-- Keep only the copies with `kp c = true`. -/
def trim (kp : ι → Bool) (P : ℕ → ℕ → Finset ι) : ℕ → ℕ → Finset ι :=
  fun r ℓ => (P r ℓ).filter fun c => kp c = true

/-- **The threaded process with removals**: at the boundary `a + 1`, every thread whose epoch ends merges its
trimmed start pools; the others keep them.

Timing: the removals `keep a` of unit `a` act once, on the unit's start pools (after inheritance and sampling),
before the merges at the end of unit `a`. A removal decided from an observation made during unit `a` (e.g. P0136's
rule (b″) right after a slot round) therefore has to be encoded in `keep (a + 1)`: it takes effect at the start of
the next unit. -/
noncomputable def tpoolsR (keep : ℕ → ι → Bool) (ωs : ι → Bool) (φ : ℕ → ℕ → ℕ → Fin K → ι → Bool) :
    ℕ → ℕ → ℕ → Finset ι
  | 0 => fun _ _ => ∅
  | a + 1 => fun r =>
      if Bt r ∣ a + 1 then
        mergeUpTo E C θ R K (φ r) a (lev r a)
          (trim (keep a) (startPools E thr0 D Lv Bt ωs a (tpoolsR keep ωs φ a)) r)
      else trim (keep a) (startPools E thr0 D Lv Bt ωs a (tpoolsR keep ωs φ a)) r

theorem trim_true (P : ℕ → ℕ → Finset ι) : trim (fun _ => true) P = P := by
  funext r ℓ; simp [trim]

theorem trim_sub (kp : ι → Bool) (P : ℕ → ℕ → Finset ι) (r ℓ : ℕ) : trim kp P r ℓ ⊆ P r ℓ :=
  Finset.filter_subset _ _

/-- Without removals it is P0065's process. -/
theorem tpoolsR_true (ωs : ι → Bool) (φ : ℕ → ℕ → ℕ → Fin K → ι → Bool) :
    ∀ a, tpoolsR E thr0 C θ R K D Lv Bt lev (fun _ _ => true) ωs φ a = tpools E thr0 C θ R K D Lv Bt lev ωs φ a
  | 0 => rfl
  | a + 1 => by
    funext r
    simp only [tpoolsR, tpools, tpoolsR_true ωs φ a, trim_true]

end Def

section Loc

variable {ι : Type*} [LinearOrder ι] [Fintype ι] {E thr0 : ι → ℕ} {C : ι → ℕ → ℝ} {θ : ℝ}
  {R K D Lv : ℕ} {Bt : ℕ → ℕ} {lev : ℕ → ℕ → ℕ}

theorem start_ok_trim {x : ℕ} {S : ℕ → ℕ → Finset ι} (h : StartOK E thr0 D Lv Bt x S) (kp : ι → Bool) :
    StartOK E thr0 D Lv Bt x (trim kp S) := fun c r ℓ hc => h c r ℓ (trim_sub kp S r ℓ hc)

/-- The location invariant (P0065's `tpools_ok`). -/
theorem tpoolsR_ok (hD : 0 < D) (hLv : 0 < Lv) (hlev : ∀ r a, lev r a + 1 < Lv) (keep : ℕ → ι → Bool)
    (ωs : ι → Bool) (φ : ℕ → ℕ → ℕ → Fin K → ι → Bool) :
    ∀ x, BdOK E thr0 D Lv Bt x (tpoolsR E thr0 C θ R K D Lv Bt lev keep ωs φ x)
  | 0 => by intro c r ℓ hc; simp [tpoolsR] at hc
  | x + 1 => by
    have hS := start_ok_trim (start_ok hD hLv (tpoolsR_ok hD hLv hlev keep ωs φ x) ωs (x := x)) (keep x)
    intro c r ℓ hc
    simp only [tpoolsR] at hc
    split_ifs at hc with hB
    · obtain ⟨⟨j', hj'⟩, hlv⟩ := mem_mergeUpTo _ _ ℓ c hc
      obtain ⟨hE, hr, hl, hrD⟩ := hS c r j' hj'
      refine ⟨by omega, by simpa using hr, ?_, hrD⟩
      rcases hlv with hlv | hlv
      · have := hlev r x; omega
      · exact (hS c r ℓ hlv).2.2.1
    · obtain ⟨hE, hr, hl, hrD⟩ := hS c r ℓ hc
      exact ⟨by omega, by simpa using hr, hl, hrD⟩

/-- The pools at boundary `a` read only the filter bits of units `< a` and the removals of units `< a`. -/
theorem tpoolsR_congr (keep keep' : ℕ → ι → Bool) (ωs : ι → Bool) (φ φ' : ℕ → ℕ → ℕ → Fin K → ι → Bool) :
    ∀ a, (∀ r, ∀ a' < a, φ r a' = φ' r a') → (∀ a' < a, keep a' = keep' a') →
      tpoolsR E thr0 C θ R K D Lv Bt lev keep ωs φ a = tpoolsR E thr0 C θ R K D Lv Bt lev keep' ωs φ' a := by
  intro a
  induction a with
  | zero => intro _ _; rfl
  | succ a ih =>
    intro h hk
    funext r
    simp only [tpoolsR]
    rw [ih (fun r a' ha' => h r a' (by omega)) (fun a' ha' => hk a' (by omega)), hk a (by omega)]
    split_ifs
    · exact Pool.P0063.mergeUpTo_congr E C θ R K (φ r) (φ' r) a (lev r a)
        (fun ℓ _ => by rw [h r a (by omega)]) _
    · rfl

end Loc


section Size

variable {ι : Type*} [LinearOrder ι] [Fintype ι] {E thr0 : ι → ℕ} {C : ι → ℕ → ℝ} {θ : ℝ}
  {R K D Lv : ℕ} {Bt : ℕ → ℕ} {lev : ℕ → ℕ → ℕ}

variable (E thr0 C θ R K D Lv Bt lev) in
/-- Good run of the process with removals: every sample has at most `s0` copies, and every merge iteration
sequence of a merge that happens brings its (trimmed) input to `max M0 (ρ · |input|)` (P0073's `GoodRunT`). -/
def GoodRunR (keep : ℕ → ι → Bool) (ωs : ι → Bool) (φ : ℕ → ℕ → ℕ → Fin K → ι → Bool) (NE s0 : ℕ)
    (M0 ρ : ℝ) : Prop :=
  (∀ a < NE, ∀ r < D, Bt r ∣ a → (newAtT E thr0 ωs a r).card ≤ s0) ∧
  ∀ a < NE, ∀ r < D, Bt r ∣ a + 1 → ∀ ℓ ≤ lev r a,
    ((iter (mstep E C (a + 1) θ R)
        (stage E C θ R K (φ r) a (trim (keep a) (startPools E thr0 D Lv Bt ωs a
          (tpoolsR E thr0 C θ R K D Lv Bt lev keep ωs φ a)) r) ℓ (ℓ + 1) ∪
         stage E C θ R K (φ r) a (trim (keep a) (startPools E thr0 D Lv Bt ωs a
          (tpoolsR E thr0 C θ R K D Lv Bt lev keep ωs φ a)) r) ℓ ℓ) K (φ r a ℓ)).card : ℝ) ≤
      max M0 (ρ * (stage E C θ R K (φ r) a (trim (keep a) (startPools E thr0 D Lv Bt ωs a
          (tpoolsR E thr0 C θ R K D Lv Bt lev keep ωs φ a)) r) ℓ (ℓ + 1) ∪
         stage E C θ R K (φ r) a (trim (keep a) (startPools E thr0 D Lv Bt ωs a
          (tpoolsR E thr0 C θ R K D Lv Bt lev keep ωs φ a)) r) ℓ ℓ).card)

/-- **Pool sizes of the threaded process on a good run.** With `S' = s0 + D·Lv·S`, `M0 ≤ S`,
`ρ (S + S') ≤ S`: at every boundary `a ≤ NE`, every level `≥ 1` has at most `S` copies, level 0 at
most `S'`, and level 0 is empty when the thread's epoch has just ended. -/
theorem tpoolsR_card_le (hB : BtHyp D Bt) (hLv : 0 < Lv) (hlev : ∀ r a, lev r a + 1 < Lv)
    (keep : ℕ → ι → Bool) (ωs : ι → Bool) (φ : ℕ → ℕ → ℕ → Fin K → ι → Bool) (NE s0 : ℕ) (M0 ρ S : ℝ)
    (hρ : 0 ≤ ρ) (hgood : GoodRunR E thr0 C θ R K D Lv Bt lev keep ωs φ NE s0 M0 ρ) (hM0 : M0 ≤ S)
    (hS0 : 0 ≤ S) (hρS : ρ * (S + (s0 + D * Lv * S)) ≤ S) :
    ∀ a ≤ NE, (∀ r ℓ, ℓ ≠ 0 → ((tpoolsR E thr0 C θ R K D Lv Bt lev keep ωs φ a r ℓ).card : ℝ) ≤ S) ∧
      (∀ r, ((tpoolsR E thr0 C θ R K D Lv Bt lev keep ωs φ a r 0).card : ℝ) ≤ s0 + D * Lv * S) ∧
      (∀ r, r < D → Bt r ∣ a → tpoolsR E thr0 C θ R K D Lv Bt lev keep ωs φ a r 0 = ∅) := by
  classical
  have hD := hB.hD
  set S' : ℝ := s0 + D * Lv * S with hS'
  have hSS : S ≤ S' := by
    have : (1 : ℝ) ≤ D * Lv := by
      have : (1 : ℕ) ≤ D * Lv := Nat.one_le_iff_ne_zero.2 (by positivity)
      exact_mod_cast this
    nlinarith [Nat.cast_nonneg (α := ℝ) s0]
  intro a
  induction a with
  | zero => intro _; simp [tpoolsR, hS0]; positivity
  | succ a ih =>
    intro ha
    obtain ⟨ihS, ih0, ihE⟩ := ih (by omega)
    set P := tpoolsR E thr0 C θ R K D Lv Bt lev keep ωs φ a
    have hcan : canonT D Bt a < D := lt_of_le_of_lt (canonT_le a) (by omega)
    have hcdvd : Bt (canonT D Bt a) ∣ a := hB.canonT_dvd a
    -- the start pools
    have hst : ∀ r, (∀ ℓ, ℓ ≠ 0 → ((startPools E thr0 D Lv Bt ωs a P r ℓ).card : ℝ) ≤ S) ∧
        ((startPools E thr0 D Lv Bt ωs a P r 0).card : ℝ) ≤ S' := by
      intro r
      constructor
      · intro ℓ hℓ
        unfold startPools sample inherit
        simp only [hℓ, false_and, if_false]
        split_ifs
        · exact ihS r ℓ hℓ
        · exact ihS r ℓ hℓ
        · simp [hS0]
      · unfold startPools sample inherit
        simp only [true_and]
        by_cases hr1 : r < canonT D Bt a
        · have hnd : ¬ Bt r ∣ a := fun h => absurd (canonT_le_of_dvd (D := D) h) (by omega)
          simp only [hr1, if_true, hnd, false_and, if_false]
          exact ih0 r
        by_cases hr2 : r = canonT D Bt a
        · subst hr2
          simp only [lt_irrefl, if_false, if_true, hcdvd, hcan, and_self]
          have hz : P (canonT D Bt a) 0 = ∅ := ihE _ hcan hcdvd
          rw [hz, Finset.empty_union]
          -- inherited copies
          have hinh : (((Finset.Ioo (canonT D Bt a) D).biUnion
              (fun r' => (Finset.range Lv).biUnion (P r'))).card : ℝ) ≤ D * Lv * S := by
            have h1 := Finset.card_biUnion_le (s := Finset.Ioo (canonT D Bt a) D)
              (t := fun r' => (Finset.range Lv).biUnion (P r'))
            have h2 : ∀ r' ∈ Finset.Ioo (canonT D Bt a) D,
                (((Finset.range Lv).biUnion (P r')).card : ℝ) ≤ Lv * S := by
              intro r' hr'
              rw [Finset.mem_Ioo] at hr'
              have h3 := Finset.card_biUnion_le (s := Finset.range Lv) (t := P r')
              have h4 : ∀ ℓ' ∈ Finset.range Lv, ((P r' ℓ').card : ℝ) ≤ S := by
                intro ℓ' _
                by_cases h0 : ℓ' = 0
                · subst h0
                  rw [ihE r' hr'.2 ((hB.dvd_of_le hr'.1.le hr'.2).trans hcdvd)]; simp [hS0]
                · exact ihS r' ℓ' h0
              calc (((Finset.range Lv).biUnion (P r')).card : ℝ)
                  ≤ ∑ ℓ' ∈ Finset.range Lv, ((P r' ℓ').card : ℝ) := by exact_mod_cast h3
                _ ≤ ∑ _ℓ' ∈ Finset.range Lv, S := Finset.sum_le_sum h4
                _ = Lv * S := by simp
            calc (((Finset.Ioo (canonT D Bt a) D).biUnion
                  (fun r' => (Finset.range Lv).biUnion (P r'))).card : ℝ)
                ≤ ∑ r' ∈ Finset.Ioo (canonT D Bt a) D,
                    (((Finset.range Lv).biUnion (P r')).card : ℝ) := by exact_mod_cast h1
              _ ≤ ∑ _r' ∈ Finset.Ioo (canonT D Bt a) D, (Lv * S : ℝ) := Finset.sum_le_sum h2
              _ ≤ D * (Lv * S) := by
                rw [Finset.sum_const, nsmul_eq_mul]
                apply mul_le_mul_of_nonneg_right _ (by positivity)
                have : (Finset.Ioo (canonT D Bt a) D).card ≤ D := by simp; omega
                exact_mod_cast this
              _ = D * Lv * S := by ring
          have hnew : ((newAtT E thr0 ωs a (canonT D Bt a)).card : ℝ) ≤ s0 := by
            exact_mod_cast hgood.1 a (by omega) _ hcan hcdvd
          calc (((Finset.Ioo (canonT D Bt a) D).biUnion
                (fun r' => (Finset.range Lv).biUnion (P r')) ∪
                newAtT E thr0 ωs a (canonT D Bt a)).card : ℝ)
              ≤ (((Finset.Ioo (canonT D Bt a) D).biUnion
                  (fun r' => (Finset.range Lv).biUnion (P r'))).card : ℝ) +
                (newAtT E thr0 ωs a (canonT D Bt a)).card := by exact_mod_cast Finset.card_union_le _ _
            _ ≤ S' := by rw [hS']; linarith
        · have hr3 : canonT D Bt a < r := by omega
          simp only [hr1, hr2, if_false]
          split_ifs with hs
          · rw [Finset.empty_union]
            have := hgood.1 a (by omega) r hs.2 hs.1
            have : ((newAtT E thr0 ωs a r).card : ℝ) ≤ s0 := by exact_mod_cast this
            have : (0 : ℝ) ≤ D * Lv * S := by positivity
            rw [hS']; linarith
          · simp; positivity
    have hstT : ∀ r, (∀ ℓ, ℓ ≠ 0 → ((trim (keep a) (startPools E thr0 D Lv Bt ωs a P) r ℓ).card : ℝ) ≤ S) ∧
        ((trim (keep a) (startPools E thr0 D Lv Bt ωs a P) r 0).card : ℝ) ≤ S' := fun r =>
      ⟨fun ℓ hℓ => le_trans (by exact_mod_cast Finset.card_filter_le _ _) ((hst r).1 ℓ hℓ),
        le_trans (by exact_mod_cast Finset.card_filter_le _ _) (hst r).2⟩
    refine ⟨?_, ?_, ?_⟩
    · intro r ℓ hℓ
      simp only [tpoolsR]
      split_ifs with hB'
      · by_cases hrD : r < D
        · exact (mergeUpTo_card hρ hM0 hρS hSS (hstT r).2 (hstT r).1 (lev r a)
            (fun ℓ' hℓ' => hgood.2 a (by omega) r hrD hB' ℓ' hℓ')).2 ℓ hℓ
        · -- threads `≥ D` are empty
          have : ∀ j, startPools E thr0 D Lv Bt ωs a P r j = ∅ := by
            intro j; ext c; simp only [Finset.notMem_empty, iff_false]; intro hc
            have := (start_ok (E := E) (thr0 := thr0) (Bt := Bt) hD hLv
              (tpoolsR_ok (E := E) (thr0 := thr0) (Bt := Bt) (C := C) (θ := θ) (R := R) (lev := lev)
                hD hLv hlev keep ωs φ a) ωs (x := a) c r j hc).2.2.2
            omega
          have hsub : ∀ c, c ∉ mergeUpTo E C θ R K (φ r) a (lev r a)
              (trim (keep a) (startPools E thr0 D Lv Bt ωs a P) r) ℓ := by
            intro c hc
            obtain ⟨⟨j, hj⟩, -⟩ := mem_mergeUpTo _ _ ℓ c hc
            have hj' := trim_sub _ _ r j hj
            rw [this j] at hj'; simp at hj'
          rw [Finset.eq_empty_of_forall_notMem hsub]; simp [hS0]
      · exact (hstT r).1 ℓ hℓ
    · intro r
      simp only [tpoolsR]
      split_ifs with hB'
      · rw [mergeUpTo_zero_level]; simp; positivity
      · exact (hstT r).2
    · intro r hrD hdvd
      simp only [tpoolsR]
      rw [if_pos hdvd, mergeUpTo_zero_level]

end Size


section Model

variable {ι : Type} [LinearOrder ι] [Fintype ι] (E thr0 : ι → ℕ) (θ : ℝ)
  (R K D Lv : ℕ) (Bt : ℕ → ℕ) (lev : ℕ → ℕ → ℕ) {NE Lt : ℕ}

/-- The (trimmed) input of the merge of level `ℓ` of thread `r` at the end of unit `a`. -/
noncomputable def mergeInR (C : ι → ℕ → ℝ) (keep : ℕ → ι → Bool) (ω : SlotT NE D Lt K → ι → Bool) (a r ℓ : ℕ) :
    Finset ι :=
  stage E C θ R K (φOfT K D ω r) a (trim (keep a) (startPools E thr0 D Lv Bt (ωsOfT E K D ω) a
      (tpoolsR E thr0 C θ R K D Lv Bt lev keep (ωsOfT E K D ω) (φOfT K D ω) a)) r) ℓ (ℓ + 1) ∪
    stage E C θ R K (φOfT K D ω r) a (trim (keep a) (startPools E thr0 D Lv Bt (ωsOfT E K D ω) a
      (tpoolsR E thr0 C θ R K D Lv Bt lev keep (ωsOfT E K D ω) (φOfT K D ω) a)) r) ℓ ℓ

/-- The input of iteration `k` of that merge. -/
noncomputable def iterInR (C : ι → ℕ → ℝ) (keep : ℕ → ι → Bool) (ω : SlotT NE D Lt K → ι → Bool) (a r ℓ : ℕ)
    (k : Fin K) : Finset ι :=
  iter (mstep E C (a + 1) θ R) (mergeInR E thr0 θ R K D Lv Bt lev C keep ω a r ℓ) k
    (fun j => φOfT K D ω r a ℓ (Fin.castLE k.2.le j))

/-- **Locality**: for fixed data, the input of iteration `s0` does not read the bits of slot `s0`. -/
theorem iterInR_local (C : ι → ℕ → ℝ) (keep : ℕ → ι → Bool) (s0 : Fin NE × Fin D × Fin (Lt + 1) × Fin K)
    (ω ω' : SlotT NE D Lt K → ι → Bool) (h : ∀ s, s ≠ Sum.inr s0 → ω s = ω' s) :
    iterInR E thr0 θ R K D Lv Bt lev C keep ω s0.1 s0.2.1 s0.2.2.1 s0.2.2.2 =
      iterInR E thr0 θ R K D Lv Bt lev C keep ω' s0.1 s0.2.1 s0.2.2.1 s0.2.2.2 := by
  obtain ⟨a, r, ℓ, k⟩ := s0
  have hs := ωsOfT_agree (E := E) ω ω' (a, r, ℓ, k) h
  have hφ1 : ∀ r', ∀ a' < a.val, φOfT K D ω r' a' = φOfT K D ω' r' a' := by
    intro r' a' ha'; funext ℓ' k'
    exact φOfT_agree ω ω' (a, r, ℓ, k) h r' a' ℓ' k' (by rintro ⟨h1, -⟩; simp at h1; omega)
  have hφ2 : ∀ ℓ' < ℓ.val, φOfT K D ω r a ℓ' = φOfT K D ω' r a ℓ' := by
    intro ℓ' hℓ'; funext k'
    exact φOfT_agree ω ω' (a, r, ℓ, k) h r a ℓ' k' (by rintro ⟨-, -, h3, -⟩; simp at h3; omega)
  have htp : tpoolsR E thr0 C θ R K D Lv Bt lev keep (ωsOfT E K D ω') (φOfT K D ω) a =
      tpoolsR E thr0 C θ R K D Lv Bt lev keep (ωsOfT E K D ω') (φOfT K D ω') a :=
    tpoolsR_congr _ _ _ _ _ a hφ1 (fun _ _ => rfl)
  unfold iterInR mergeInR
  simp only
  rw [hs, htp]
  rw [stage_congr (φOfT K D ω r) (φOfT K D ω' r) a (ℓ : ℕ) _ (fun ℓ' hℓ' => by rw [hφ2 ℓ' hℓ'])]
  congr 1
  funext j
  apply φOfT_agree ω ω' (a, r, ℓ, k) h
  rintro ⟨-, -, -, h4⟩
  have := congrArg Fin.val h4
  simp at this; omega

/-- The pools at boundary `a` read the cover data only up to time `a`. -/
theorem tpoolsR_congrC (C C' : ι → ℕ → ℝ) (keep : ℕ → ι → Bool) (ωs : ι → Bool)
    (φ : ℕ → ℕ → ℕ → Fin K → ι → Bool) :
    ∀ a, (∀ x u, u ≤ a → C x u = C' x u) →
      tpoolsR E thr0 C θ R K D Lv Bt lev keep ωs φ a = tpoolsR E thr0 C' θ R K D Lv Bt lev keep ωs φ a := by
  intro a
  induction a with
  | zero => intro _; rfl
  | succ a ih =>
    intro h
    funext r
    simp only [tpoolsR]
    rw [ih (fun x u hu => h x u (by omega))]
    split_ifs
    · exact Pool.P0083.mergeUpTo_congr E θ R K C C' (φ r) a _ (fun j x _ u hu => h x u hu) (lev r a)
    · rfl

/-- The input of a merge iteration at the end of unit `a` reads the cover data only up to time `a + 1` and the
removals only of units `≤ a`. -/
theorem iterInR_congr (C C' : ι → ℕ → ℝ) (keep keep' : ℕ → ι → Bool) (ω : SlotT NE D Lt K → ι → Bool)
    (a r ℓ : ℕ) (k : Fin K) (hC : ∀ x u, u ≤ a + 1 → C x u = C' x u) (hk : ∀ a' ≤ a, keep a' = keep' a') :
    iterInR E thr0 θ R K D Lv Bt lev C keep ω a r ℓ k = iterInR E thr0 θ R K D Lv Bt lev C' keep' ω a r ℓ k := by
  have htp : tpoolsR E thr0 C θ R K D Lv Bt lev keep (ωsOfT E K D ω) (φOfT K D ω) a =
      tpoolsR E thr0 C' θ R K D Lv Bt lev keep' (ωsOfT E K D ω) (φOfT K D ω) a := by
    rw [tpoolsR_congrC E thr0 θ R K D Lv Bt lev C C' keep _ _ a (fun x u hu => hC x u (by omega))]
    exact tpoolsR_congr _ _ _ _ _ a (fun _ _ _ => rfl) (fun a' ha' => hk a' ha'.le)
  unfold iterInR mergeInR
  rw [htp, hk a le_rfl, Pool.P0109.stage_congrC E θ R K C C' _ a _ hC ℓ]
  exact Pool.P0083.iter_congr E (a + 1) θ R C C' _ (fun x _ u hu => hC x u hu) _ _

/-- Copies in a merge iteration input at the end of unit `a` entered by `a`. -/
theorem E_le_of_mem_iterInR (hD : 0 < D) (hLv : 0 < Lv) (hlev : ∀ r a, lev r a + 1 < Lv)
    (C : ι → ℕ → ℝ) (keep : ℕ → ι → Bool) (ω : SlotT NE D Lt K → ι → Bool) (a r ℓ : ℕ) (k : Fin K) :
    ∀ c ∈ iterInR E thr0 θ R K D Lv Bt lev C keep ω a r ℓ k, E c ≤ a + 1 := by
  intro c hc
  have h1 := iter_sub (mstep E C (a + 1) θ R) _ (mstep_sub E C (a + 1) θ R) k _ hc
  unfold mergeInR at h1
  have hS := start_ok_trim (start_ok (E := E) (thr0 := thr0) (Bt := Bt) hD hLv
    (tpoolsR_ok (E := E) (thr0 := thr0) (Bt := Bt) (C := C) (θ := θ) (R := R) (lev := lev)
      hD hLv hlev keep (ωsOfT E K D ω) (φOfT K D ω) a) (ωsOfT E K D ω) (x := a)) (keep a)
  have hstage : ∀ m j, c ∈ stage E C θ R K (φOfT K D ω r) a (trim (keep a) (startPools E thr0 D Lv Bt
      (ωsOfT E K D ω) a (tpoolsR E thr0 C θ R K D Lv Bt lev keep (ωsOfT E K D ω) (φOfT K D ω) a)) r) m j →
      E c ≤ a + 1 := by
    intro m j hm
    cases m with
    | zero => exact ((hS c r j hm).1).trans (by omega)
    | succ m =>
      obtain ⟨⟨j', hj'⟩, -⟩ := mem_mergeUpTo m _ j c hm
      exact ((hS c r j' hj').1).trans (by omega)
  rcases Finset.mem_union.1 h1 with h | h
  · exact hstage _ _ h
  · exact hstage _ _ h

end Model


section Prob

variable {ι : Type} [LinearOrder ι] [Fintype ι] (E thr0 : ι → ℕ) (θ : ℝ)
  (R K D Lv : ℕ) (Bt : ℕ → ℕ) (lev : ℕ → ℕ → ℕ) {NE Lt : ℕ} (M0 : ℝ) (kk : ℕ)

/-- **Deterministic step**: no large sample and no bad merge iteration ⇒ a good run. -/
theorem goodRunR_of_noBad (hD : 0 < D) (hLv : 0 < Lv) (hlev : ∀ r a, lev r a + 1 < Lv)
    (C : ι → ℕ → ℝ) (keep : ℕ → ι → Bool) (ω : SlotT NE D Lt K → ι → Bool) (s0 : ℕ)
    (hlevLt : ∀ a < NE, ∀ r < D, lev r a ≤ Lt) (hR : 1 ≤ R) (hM0 : 0 ≤ M0)
    (hs : ∀ (a : Fin NE) (r : Fin D), ¬ s0 < (newAtT E thr0 (ωsOfT E K D ω) a r).card)
    (hm : ∀ s : Fin NE × Fin D × Fin (Lt + 1) × Fin K,
      ¬ Pool.P0063.Abad E C θ R M0 s.1 (iterInR E thr0 θ R K D Lv Bt lev C keep ω s.1 s.2.1 s.2.2.1 s.2.2.2)
        ((iterInR E thr0 θ R K D Lv Bt lev C keep ω s.1 s.2.1 s.2.2.1 s.2.2.2).filter
          (fun c => ω (Sum.inr s) c = true))) :
    GoodRunR E thr0 C θ R K D Lv Bt lev keep (ωsOfT E K D ω) (φOfT K D ω) NE s0 M0
      ((1 - 1 / (4 * R : ℝ)) ^ K) := by
  classical
  refine ⟨fun a ha r hr _ => not_lt.mp (hs ⟨a, ha⟩ ⟨r, hr⟩), ?_⟩
  intro a ha r hr _ ℓ hℓ
  have hRpos : (0 : ℝ) < R := by exact_mod_cast hR
  have hε0 : 0 ≤ 1 / (4 * R : ℝ) := by positivity
  have hε1 : 1 / (4 * R : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]; have : (1 : ℝ) ≤ R := by exact_mod_cast hR
    linarith
  by_contra hbad
  have hany := mt (card_iter_le (mstep E C (a + 1) θ R) (mstep_sub E C (a + 1) θ R)
    (mergeInR E thr0 θ R K D Lv Bt lev C keep ω a r ℓ) M0 (1 / (4 * R : ℝ)) hM0 hε0 hε1 K
    (φOfT K D ω r a ℓ)) hbad
  obtain ⟨k, hk⟩ := Pool.P0063.exists_bad_of_anyBad _ _ _ K (φOfT K D ω r a ℓ) (not_not.mp hany)
  have hℓ' : ℓ < Lt + 1 := by have := hlevLt a ha r hr; omega
  apply hm (⟨a, ha⟩, ⟨r, hr⟩, ⟨ℓ, hℓ'⟩, k)
  have hit : iterInR E thr0 θ R K D Lv Bt lev C keep ω (⟨a, ha⟩ : Fin NE) (⟨r, hr⟩ : Fin D)
      (⟨ℓ, hℓ'⟩ : Fin (Lt + 1)) k =
      iter (mstep E C (a + 1) θ R) (mergeInR E thr0 θ R K D Lv Bt lev C keep ω a r ℓ) k
        (fun j => φOfT K D ω r a ℓ (Fin.castLE k.2.le j)) := rfl
  rw [hit]
  refine ⟨?_, hk.1, ?_⟩
  · intro i hi
    exact E_le_of_mem_iterInR E thr0 θ R K D Lv Bt lev hD hLv hlev C keep ω a r ℓ k i hi
  · have h2 := hk.2
    have hφ : φOfT K D ω r a ℓ k = ω (Sum.inr (⟨a, ha⟩, ⟨r, hr⟩, ⟨ℓ, hℓ'⟩, k)) :=
      φOfT_eq ω ⟨a, ha⟩ ⟨r, hr⟩ ⟨ℓ, hℓ'⟩ k
    unfold mstep at h2
    rw [hφ] at h2
    exact h2

variable (Cω : (SlotT NE D Lt K → ι → Bool) → ι → ℕ → ℝ) (kω : (SlotT NE D Lt K → ι → Bool) → ℕ → ι → Bool)

open Classical in
/-- **One merge iteration is bad with probability at most `delta`**, for cover data and removals that depend on the
coins but not on the iteration's own filter bits (`hCloc`, `hKloc`). -/
theorem iter_slot_le_R {ps p : ℝ} (hps : 0 ≤ ps ∧ ps ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hE : Monotone E)
    (hCloc : ∀ (s0 : Fin NE × Fin D × Fin (Lt + 1) × Fin K) (ω ω' : SlotT NE D Lt K → ι → Bool),
      (∀ s, s ≠ Sum.inr s0 → ω s = ω' s) → ∀ x u, u ≤ (s0.1 : ℕ) + 1 → Cω ω x u = Cω ω' x u)
    (hKloc : ∀ (s0 : Fin NE × Fin D × Fin (Lt + 1) × Fin K) (ω ω' : SlotT NE D Lt K → ι → Bool),
      (∀ s, s ≠ Sum.inr s0 → ω s = ω' s) → ∀ a' ≤ (s0.1 : ℕ), kω ω a' = kω ω' a')
    (Tmax : ℝ) (hC : ∀ (ω : SlotT NE D Lt K → ι → Bool) i a b, a ≤ b → b ≤ NE →
      0 ≤ Lint (Cω ω) i a b ∧ Lint (Cω ω) i a b ≤ Tmax)
    (hR : 1 ≤ R) (hT : Tmax ≤ 2 ^ (R - 1) * θ) (hM0 : 16 * R ≤ M0) (hk : 4 * R * kk ≤ M0)
    (hp : p * (Real.exp 1 - 1) ≤ 1 / (32 * R)) (s0 : Fin NE × Fin D × Fin (Lt + 1) × Fin K) :
    ∑ ω, bw2 (qOfT K D ps p) ω *
        (if Pool.P0063.Abad E (Cω ω) θ R M0 s0.1
            (iterInR E thr0 θ R K D Lv Bt lev (Cω ω) (kω ω) ω s0.1 s0.2.1 s0.2.2.1 s0.2.2.2)
            ((iterInR E thr0 θ R K D Lv Bt lev (Cω ω) (kω ω) ω s0.1 s0.2.1 s0.2.2.1 s0.2.2.2).filter
              (fun c => ω (Sum.inr s0) c = true))
          then 1 else 0) ≤ delta (Fintype.card ι) p R kk M0 := by
  have hq01 : ∀ (s : SlotT NE D Lt K) (c : ι), 0 ≤ qOfT K D ps p s c ∧ qOfT K D ps p s c ≤ 1 := by
    intro s c; cases s <;> simp [qOfT, hps, hp0, hp1]
  have hw : ∀ ω : SlotT NE D Lt K → ι → Bool, 0 ≤ bw2 (qOfT K D ps p) ω := fun ω =>
    Finset.prod_nonneg fun s _ => Finset.prod_nonneg fun c _ => by
      split_ifs
      · exact (hq01 s c).1
      · linarith [(hq01 s c).2]
  set X : (SlotT NE D Lt K → ι → Bool) → Finset ι := fun ω =>
    iterInR E thr0 θ R K D Lv Bt lev (Cω ω) (kω ω) ω s0.1 s0.2.1 s0.2.2.1 s0.2.2.2 with hXdef
  have hX : ∀ ω ω', (∀ s, s ≠ Sum.inr s0 → ω s = ω' s) → X ω = X ω' := by
    intro ω ω' h
    simp only [hXdef]
    rw [iterInR_congr E thr0 θ R K D Lv Bt lev _ _ _ _ ω _ _ _ _ (fun x u hu => hCloc s0 ω ω' h x u hu)
      (fun a' ha' => hKloc s0 ω ω' h a' ha')]
    exact iterInR_local E thr0 θ R K D Lv Bt lev _ _ s0 ω ω' h
  set G : (SlotT NE D Lt K → ι → Bool) → Finset ι → ℝ := fun ω F =>
    if Pool.P0063.Abad E (Cω ω) θ R M0 s0.1 (X ω) F then 1 else 0 with hGdef
  have hG : ∀ ω ω', (∀ s, s ≠ Sum.inr s0 → ω s = ω' s) → G ω = G ω' := by
    intro ω ω' h
    funext F
    simp only [hGdef, hX ω ω' h]
    have hc := hCloc s0 ω ω' h
    have hfr : ∀ Q, filterRound E (Cω ω) ((s0.1 : ℕ) + 1) θ Q F R =
        filterRound E (Cω ω') ((s0.1 : ℕ) + 1) θ Q F R := fun Q =>
      Pool.P0083.filterRound_congr E ((s0.1 : ℕ) + 1) θ _ _ Q F R (fun x _ u hu => hc x u hu)
        (fun x _ u hu => hc x u hu)
    unfold Pool.P0063.Abad
    rw [hfr]
  have key := fresh_slot (qOfT K D ps p) (Sum.inr s0) p (fun c => rfl) X hX G hG
  calc _ = ∑ ω, bw2 (qOfT K D ps p) ω * G ω ((X ω).filter (fun c => ω (Sum.inr s0) c = true)) := rfl
    _ = _ := key
    _ ≤ ∑ ω, bw2 (qOfT K D ps p) ω * delta (Fintype.card ι) p R kk M0 := by
        refine Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (hw ω)
        exact Pool.P0109.abad_le E θ R M0 kk (Cω ω) hp0 hp1 hE s0.1 Tmax
          (fun i a b hab hb => hC ω i a b hab (hb.trans s0.1.2)) hR hT hM0 hk hp (X ω)
    _ = delta (Fintype.card ι) p R kk M0 := by rw [← Finset.sum_mul, sum_bw2, one_mul]

/-- Bad events: a large sample of (unit, thread), or a bad merge iteration. -/
def badEvR (s0 : ℕ) :
    ((Fin NE × Fin D) ⊕ (Fin NE × Fin D × Fin (Lt + 1) × Fin K)) → (SlotT NE D Lt K → ι → Bool) → Prop
  | Sum.inl ar, ω => s0 < (newAtT E thr0 (ωsOfT E K D ω) ar.1 ar.2).card
  | Sum.inr s, ω => Pool.P0063.Abad E (Cω ω) θ R M0 s.1
      (iterInR E thr0 θ R K D Lv Bt lev (Cω ω) (kω ω) ω s.1 s.2.1 s.2.2.1 s.2.2.2)
      ((iterInR E thr0 θ R K D Lv Bt lev (Cω ω) (kω ω) ω s.1 s.2.1 s.2.2.1 s.2.2.2).filter
        (fun c => ω (Sum.inr s) c = true))

open Classical in
/-- **Good run of the process with adapted cover data and adapted removals**: over P0073's coin array, it fails
`GoodRunR` with probability at most `NE·D·δs + NE·D·(Lt+1)·K·delta` (P0073's bound). -/
theorem prob_not_goodRunR {ps p : ℝ} (hps : 0 ≤ ps ∧ ps ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hE : Monotone E) (hD : 0 < D) (hLv : 0 < Lv) (hlev : ∀ r a, lev r a + 1 < Lv)
    (hCloc : ∀ (s0 : Fin NE × Fin D × Fin (Lt + 1) × Fin K) (ω ω' : SlotT NE D Lt K → ι → Bool),
      (∀ s, s ≠ Sum.inr s0 → ω s = ω' s) → ∀ x u, u ≤ (s0.1 : ℕ) + 1 → Cω ω x u = Cω ω' x u)
    (hKloc : ∀ (s0 : Fin NE × Fin D × Fin (Lt + 1) × Fin K) (ω ω' : SlotT NE D Lt K → ι → Bool),
      (∀ s, s ≠ Sum.inr s0 → ω s = ω' s) → ∀ a' ≤ (s0.1 : ℕ), kω ω a' = kω ω' a')
    (Tmax : ℝ) (hC : ∀ (ω : SlotT NE D Lt K → ι → Bool) i a b, a ≤ b → b ≤ NE →
      0 ≤ Lint (Cω ω) i a b ∧ Lint (Cω ω) i a b ≤ Tmax)
    (hR : 1 ≤ R) (hT : Tmax ≤ 2 ^ (R - 1) * θ) (hM0 : 16 * R ≤ M0) (hk : 4 * R * kk ≤ M0)
    (hp : p * (Real.exp 1 - 1) ≤ 1 / (32 * R)) (hlevLt : ∀ a < NE, ∀ r < D, lev r a ≤ Lt)
    (s0 : ℕ) (δs : ℝ)
    (hs : ∀ a r : ℕ, a < NE → r < D →
      ∑ F ∈ (Finset.univ.filter fun c => E c = a ∧ thr0 c = r).powerset,
        ps ^ F.card * (1 - ps) ^ ((Finset.univ.filter fun c => E c = a ∧ thr0 c = r).card - F.card) *
          (if s0 < F.card then 1 else 0) ≤ δs) :
    ∑ ω : SlotT NE D Lt K → ι → Bool, bw2 (qOfT K D ps p) ω *
        (if GoodRunR E thr0 (Cω ω) θ R K D Lv Bt lev (kω ω) (ωsOfT E K D ω)
            (φOfT K D ω) NE s0 M0 ((1 - 1 / (4 * R : ℝ)) ^ K) then 0 else 1)
      ≤ NE * D * δs + NE * D * (Lt + 1) * K * delta (Fintype.card ι) p R kk M0 := by
  have hq01 : ∀ (s : SlotT NE D Lt K) (c : ι), 0 ≤ qOfT K D ps p s c ∧ qOfT K D ps p s c ≤ 1 := by
    intro s c; cases s <;> simp [qOfT, hps, hp0, hp1]
  have hw : ∀ ω : SlotT NE D Lt K → ι → Bool, 0 ≤ bw2 (qOfT K D ps p) ω := fun ω =>
    Finset.prod_nonneg fun s _ => Finset.prod_nonneg fun c _ => by
      split_ifs
      · exact (hq01 s c).1
      · linarith [(hq01 s c).2]
  have hM0' : 0 ≤ M0 := le_trans (by positivity) hM0
  let P : ((Fin NE × Fin D) ⊕ (Fin NE × Fin D × Fin (Lt + 1) × Fin K)) → (SlotT NE D Lt K → ι → Bool) → Prop :=
    fun b ω => badEvR E thr0 θ R K D Lv Bt lev M0 Cω kω s0 b ω
  have hpt : ∀ ω, (if GoodRunR E thr0 (Cω ω) θ R K D Lv Bt lev (kω ω)
      (ωsOfT E K D ω) (φOfT K D ω) NE s0 M0 ((1 - 1 / (4 * R : ℝ)) ^ K) then (0 : ℝ) else 1) ≤
      ∑ b, if P b ω then 1 else 0 := by
    intro ω
    by_cases hg : GoodRunR E thr0 (Cω ω) θ R K D Lv Bt lev (kω ω)
        (ωsOfT E K D ω) (φOfT K D ω) NE s0 M0 ((1 - 1 / (4 * R : ℝ)) ^ K)
    · rw [if_pos hg]; exact Finset.sum_nonneg fun b _ => by split_ifs <;> norm_num
    · rw [if_neg hg]
      have : ∃ b, P b ω := by
        by_contra hno
        push Not at hno
        exact hg (goodRunR_of_noBad E thr0 θ R K D Lv Bt lev M0 hD hLv hlev (Cω ω) (kω ω) ω s0 hlevLt hR hM0'
          (fun a r => hno (Sum.inl (a, r))) (fun s => hno (Sum.inr s)))
      obtain ⟨b, hb⟩ := this
      calc (1 : ℝ) = if P b ω then 1 else 0 := by rw [if_pos hb]
        _ ≤ ∑ b, if P b ω then 1 else 0 :=
            Finset.single_le_sum (f := fun b => if P b ω then (1:ℝ) else 0)
              (fun b _ => by split_ifs <;> norm_num) (Finset.mem_univ b)
  calc _ ≤ ∑ ω : SlotT NE D Lt K → ι → Bool, bw2 (qOfT K D ps p) ω *
          ∑ b, (if P b ω then (1 : ℝ) else 0) :=
        Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hpt ω) (hw ω)
    _ = ∑ b, ∑ ω, bw2 (qOfT K D ps p) ω * (if P b ω then 1 else 0) := by
        rw [Finset.sum_comm]; simp only [Finset.mul_sum]
    _ = ∑ ar : Fin NE × Fin D, ∑ ω, bw2 (qOfT K D ps p) ω * (if P (Sum.inl ar) ω then 1 else 0) +
          ∑ sl : Fin NE × Fin D × Fin (Lt + 1) × Fin K, ∑ ω, bw2 (qOfT K D ps p) ω *
            (if P (Sum.inr sl) ω then 1 else 0) := Fintype.sum_sum_type _
    _ ≤ ∑ _ar : Fin NE × Fin D, δs +
          ∑ _s : Fin NE × Fin D × Fin (Lt + 1) × Fin K, delta (Fintype.card ι) p R kk M0 := by
        apply add_le_add
        · refine Finset.sum_le_sum fun ar _ => le_of_eq_of_le ?_
            (sample_slot_le_T E thr0 K D (Lt := Lt) hps hp0 hp1 s0 δs hs ar.1 ar.2)
          exact Finset.sum_congr rfl fun ω _ => by congr 1; exact if_congr Iff.rfl rfl rfl
        · refine Finset.sum_le_sum fun sl _ => le_of_eq_of_le ?_
            (iter_slot_le_R E thr0 θ R K D Lv Bt lev M0 kk Cω kω hps hp0 hp1 hE hCloc hKloc Tmax hC hR hT hM0 hk
              hp sl)
          exact Finset.sum_congr rfl fun ω _ => by congr 1
    _ = NE * D * δs + NE * D * (Lt + 1) * K * delta (Fintype.card ι) p R kk M0 := by
        rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_univ, Fintype.card_prod,
          Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
          Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
        push_cast; ring

open Classical in
/-- **High-probability pool sizes with adapted data and adapted removals** (composition of `tpoolsR_card_le` and
`prob_not_goodRunR`, as P0073's `prob_tpools_large_le`): except on coins of total weight at most
`NE·D·δs + NE·D·(Lt+1)·K·delta`, at every boundary `a ≤ NE` every level `≥ 1` has at most `S` copies and level 0
at most `s0 + D·Lv·S`. -/
theorem prob_tpoolsR_large_le {ps p : ℝ} (hps : 0 ≤ ps ∧ ps ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hE : Monotone E) (hB : BtHyp D Bt) (hLv : 0 < Lv) (hlev : ∀ r a, lev r a + 1 < Lv)
    (hCloc : ∀ (s0 : Fin NE × Fin D × Fin (Lt + 1) × Fin K) (ω ω' : SlotT NE D Lt K → ι → Bool),
      (∀ s, s ≠ Sum.inr s0 → ω s = ω' s) → ∀ x u, u ≤ (s0.1 : ℕ) + 1 → Cω ω x u = Cω ω' x u)
    (hKloc : ∀ (s0 : Fin NE × Fin D × Fin (Lt + 1) × Fin K) (ω ω' : SlotT NE D Lt K → ι → Bool),
      (∀ s, s ≠ Sum.inr s0 → ω s = ω' s) → ∀ a' ≤ (s0.1 : ℕ), kω ω a' = kω ω' a')
    (Tmax : ℝ) (hC : ∀ (ω : SlotT NE D Lt K → ι → Bool) i a b, a ≤ b → b ≤ NE →
      0 ≤ Lint (Cω ω) i a b ∧ Lint (Cω ω) i a b ≤ Tmax)
    (hR : 1 ≤ R) (hT : Tmax ≤ 2 ^ (R - 1) * θ) (hM0 : 16 * R ≤ M0) (hk : 4 * R * kk ≤ M0)
    (hp : p * (Real.exp 1 - 1) ≤ 1 / (32 * R)) (hlevLt : ∀ a < NE, ∀ r < D, lev r a ≤ Lt)
    (s0 : ℕ) (δs : ℝ)
    (hs : ∀ a r : ℕ, a < NE → r < D →
      ∑ F ∈ (Finset.univ.filter fun c => E c = a ∧ thr0 c = r).powerset,
        ps ^ F.card * (1 - ps) ^ ((Finset.univ.filter fun c => E c = a ∧ thr0 c = r).card - F.card) *
          (if s0 < F.card then 1 else 0) ≤ δs)
    (S : ℝ) (hM0S : M0 ≤ S) (hS0 : 0 ≤ S)
    (hρS : (1 - 1 / (4 * R : ℝ)) ^ K * (S + (s0 + D * Lv * S)) ≤ S) :
    ∑ ω : SlotT NE D Lt K → ι → Bool, bw2 (qOfT K D ps p) ω *
        (if ∀ a ≤ NE, (∀ r ℓ, ℓ ≠ 0 →
            ((tpoolsR E thr0 (Cω ω) θ R K D Lv Bt lev (kω ω) (ωsOfT E K D ω) (φOfT K D ω) a r ℓ).card : ℝ) ≤ S) ∧
            (∀ r, ((tpoolsR E thr0 (Cω ω) θ R K D Lv Bt lev (kω ω) (ωsOfT E K D ω) (φOfT K D ω) a r 0).card : ℝ) ≤
              s0 + D * Lv * S)
          then 0 else 1)
      ≤ NE * D * δs + NE * D * (Lt + 1) * K * delta (Fintype.card ι) p R kk M0 := by
  have hq01 : ∀ (s : SlotT NE D Lt K) (c : ι), 0 ≤ qOfT K D ps p s c ∧ qOfT K D ps p s c ≤ 1 := by
    intro s c; cases s <;> simp [qOfT, hps, hp0, hp1]
  have hRpos : (0 : ℝ) < R := by exact_mod_cast hR
  have hρ0 : 0 ≤ (1 - 1 / (4 * R : ℝ)) ^ K := by
    apply pow_nonneg
    rw [sub_nonneg, div_le_one (by positivity)]
    have : (1 : ℝ) ≤ R := by exact_mod_cast hR
    linarith
  refine le_trans (Finset.sum_le_sum fun ω _ => ?_)
    (prob_not_goodRunR E thr0 θ R K D Lv Bt lev M0 kk Cω kω hps hp0 hp1 hE hB.hD hLv hlev hCloc hKloc Tmax hC
      hR hT hM0 hk hp hlevLt s0 δs hs)
  apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun s _ => Finset.prod_nonneg fun c _ => by
    split_ifs
    · exact (hq01 s c).1
    · linarith [(hq01 s c).2])
  by_cases hg : GoodRunR E thr0 (Cω ω) θ R K D Lv Bt lev (kω ω) (ωsOfT E K D ω) (φOfT K D ω) NE s0 M0
      ((1 - 1 / (4 * R : ℝ)) ^ K)
  · rw [if_pos (fun a ha => ⟨(tpoolsR_card_le hB hLv hlev _ _ _ NE s0 M0 _ S hρ0 hg hM0S hS0 hρS a ha).1,
      (tpoolsR_card_le hB hLv hlev _ _ _ NE s0 M0 _ S hρ0 hg hM0S hS0 hρS a ha).2.1⟩)]
    split_ifs <;> norm_num
  · rw [if_neg hg]; split_ifs <;> norm_num

end Prob

end Pool.P0155
