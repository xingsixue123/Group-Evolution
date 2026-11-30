import Pool.Prelude
import Pool.P0068.Locality
import Pool.P0061.Process
import Pool.P0070.Relabel

/-!
# One-free-query sub-pool process with slot-estimated covers

Peng–Rubinstein's sub-pool process (P0052) in the one-free-query setting: each round, one of `S` slots is drawn,
and the copy occupying it (if any) is observed. The cover data are the importance-weighted estimates
`S · loss` collected this way, so they are **endogenous**: which copy is observed depends on the pool.

* `runO ord ωs φ y`: the process with slot order `ord`, sampling bits `ωs`, filter bits `φ` and slot draws `y`.
  Each epoch has `B` rounds. At the start of epoch `a` the copies entering at `a` join level `0` (as in P0052). The
  pool's members are laid out in the slots in the order `ord`; if there are more than `S` of them, nothing is
  observed in that epoch (`obs`). At the end of the epoch the levels are merged with P0052's `mergeUpTo`, using the
  estimated cumulative losses.
* `ordPlain`: entry order (the order of `ι`), which is what an algorithm uses. `ordLast c`: the same, but with the
  designated copy `c` in the last occupied slot (an analysis device).

Main results.
* `runO_erase` (**copy-last non-interference, pathwise**; all-slots form only: the event "all of `c`'s filter bits
  are `false`" has exponentially small probability on a finite horizon, so a slot-restricted version is still needed
  for P0048-style counting): if `c`'s filter bits are all `false` and the copy-last run
  never overflows the slots before epoch `A`, then up to epoch `A` the copy-last run with `c` sampled and the
  plain run without `c` (all other coins and all slot draws equal) have the same sub-pools up to `c`, and every copy
  other than `c` has the same estimated cover data.
* `runO_eq_pools` (**bridge to P0052**): for any slot order, `runO` is P0052's `pools` run with the realized
  estimated cover data `Cfin`. So the deterministic single-run P0052 lemmas (for example `pools_card_le`, under its
  own good-run hypothesis) apply with `C := Cfin`, with conclusions about the ESTIMATES. P0061's certificate transfer
  does not apply as stated: the run with the copy and the copy-free run carry different `Cfin`, which agree only off
  `c`. It also needs concentration to turn estimated into true losses.
* `sum_runO_order` (**the law step**): with slot draws uniform on the `S` slots, the plain run and the copy-last run
  have the same law of the state after `A` epochs (P0070's adapted relabeling, with the slot permutation `tau`
  between the two orders, `runO_relabel`).
-/

open Finset Pool.P0030 Pool.P0034 Pool.P0042 Pool.P0052 Pool.P0068

namespace Pool.P0088

variable {ι : Type*} [LinearOrder ι] (E : ι → ℕ) (θ : ℝ) (R : ℕ)

/-- Two cover data that agree except at the copy `c`. -/
def AgreeOffC (c : ι) (C C' : ι → ℕ → ℝ) : Prop := ∀ x, x ≠ c → C x = C' x

theorem covered_congr_off {c : ι} {C C' : ι → ℕ → ℝ} (hC : AgreeOffC c C C') (t : ℕ) {F : Finset ι}
    (hF : c ∉ F) {j : ι} (hj : j ≠ c) (len : ℕ) :
    Covered E C t θ F j len ↔ Covered E C' t θ F j len := by
  refine covered_congr (E := E) (t := t) θ (S := Set.univ) (fun _ _ => trivial) trivial trivial ?_ ?_
  · intro f hf e₁ _ e₂ _ _ _
    have hfc : f ≠ c := by rintro rfl; exact hF hf
    simp [Lint, hC f hfc]
  · intro _; simp [Lint, hC j hj]

theorem mstep_erase_C (c : ι) {C C' : ι → ℕ → ℝ} (hC : AgreeOffC c C C') (t : ℕ) (y y' : ι → Bool)
    (hc : y c = false) (h : AgreeOff c y y') (Q : Finset ι) :
    (mstep E C t θ R Q y).erase c = mstep E C' t θ R (Q.erase c) y' := by
  classical
  unfold mstep filterRound
  rw [← Fof_erase c y y' hc h Q]
  have hcF : c ∉ Fof Q y := by simp [Fof, hc]
  ext x
  simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro ⟨hxc, (⟨hxQ, hnc⟩ | hxF)⟩
    · exact Or.inl ⟨⟨hxc, hxQ⟩, fun hcov => hnc ((covered_congr_off E θ hC t hcF hxc R).2 hcov)⟩
    · exact Or.inr hxF
  · rintro (⟨⟨hxc, hxQ⟩, hnc⟩ | hxF)
    · exact ⟨hxc, Or.inl ⟨hxQ, fun hcov => hnc ((covered_congr_off E θ hC t hcF hxc R).1 hcov)⟩⟩
    · exact ⟨fun h' => hcF (h' ▸ hxF), Or.inr hxF⟩

theorem iter_erase_C (c : ι) {C C' : ι → ℕ → ℝ} (hC : AgreeOffC c C C') (t : ℕ) :
    ∀ (K : ℕ) (φ φ' : Fin K → ι → Bool), (∀ k, φ k c = false) →
    (∀ k, AgreeOff c (φ k) (φ' k)) → ∀ Q : Finset ι,
    (iter (mstep E C t θ R) Q K φ).erase c = iter (mstep E C' t θ R) (Q.erase c) K φ' := by
  intro K
  induction K with
  | zero => intro φ φ' _ _ Q; rfl
  | succ K ih =>
    intro φ φ' hc h Q
    simp only [iter]
    rw [mstep_erase_C E θ R c hC t _ _ (hc _) (h _)]
    rw [ih (Fin.init φ) (Fin.init φ') (fun k => hc _) (fun k => h _) Q]


variable [Fintype ι] (K : ℕ)

theorem mergeOne_erase_C (c : ι) {C C' : ι → ℕ → ℝ} (hC : AgreeOffC c C C')
    (φ φ' : ℕ → ℕ → Fin K → ι → Bool) (hφ : ∀ a ℓ k, φ a ℓ k c = false)
    (hφ' : ∀ a ℓ k, AgreeOff c (φ a ℓ k) (φ' a ℓ k)) (a ℓ : ℕ) (P : ℕ → Finset ι) (j : ℕ) :
    (mergeOne E C θ R K φ a ℓ P j).erase c = mergeOne E C' θ R K φ' a ℓ (fun i => (P i).erase c) j := by
  classical
  unfold mergeOne
  rw [erase_update]
  congr 1
  · funext i
    rw [erase_update, iter_erase_C E θ R c hC (a + 1) K (φ a ℓ) (φ' a ℓ) (hφ a ℓ) (hφ' a ℓ),
      Finset.erase_union_distrib]

theorem mergeUpTo_erase_C (c : ι) {C C' : ι → ℕ → ℝ} (hC : AgreeOffC c C C')
    (φ φ' : ℕ → ℕ → Fin K → ι → Bool) (hφ : ∀ a ℓ k, φ a ℓ k c = false)
    (hφ' : ∀ a ℓ k, AgreeOff c (φ a ℓ k) (φ' a ℓ k)) (a : ℕ) :
    ∀ (m : ℕ) (P : ℕ → Finset ι) (j : ℕ),
      (mergeUpTo E C θ R K φ a m P j).erase c = mergeUpTo E C' θ R K φ' a m (fun i => (P i).erase c) j := by
  intro m
  induction m with
  | zero => intro P j; exact mergeOne_erase_C E θ R K c hC φ φ' hφ hφ' a 0 P j
  | succ m ih =>
    intro P j
    simp only [mergeUpTo]
    rw [mergeOne_erase_C E θ R K c hC φ φ' hφ hφ' a (m + 1)]
    congr 1
    funext i
    exact ih P i


/-! ### The one-free-query process with slot-estimated covers -/

/-- All copies present in some sub-pool. -/
noncomputable def members (P : ℕ → Finset ι) : Finset ι := by
  classical exact Finset.univ.filter fun x => ∃ ℓ, x ∈ P ℓ

/-- Plain slot order: entry order (the order of `ι`). -/
def ordPlain (Q : Finset ι) : List ι := Q.sort (· ≤ ·)

/-- Copy-last slot order for a designated copy `c`. -/
def ordLast (c : ι) (Q : Finset ι) : List ι :=
  (Q.erase c).sort (· ≤ ·) ++ (if c ∈ Q then [c] else [])

variable {n : ℕ} (arm : ι → Fin n) (ℓ : ℕ → Fin n → ℝ) (B S : ℕ)

/-- Epoch-`a` estimate of copy `x`'s loss: the occupant of the slot drawn at each round of the epoch is observed,
importance-weighted by the number of slots `S`. -/
noncomputable def epochEst (L : List ι) (y : ℕ → ℕ) (a : ℕ) (x : ι) : ℝ :=
  ∑ r ∈ range B, if L[y (a * B + r)]? = some x then (S : ℝ) * ℓ (a * B + r) (arm x) else 0

/-- State: the sub-pools and the cumulative estimates (`Ch e x`: estimate of `x` over epochs `< e`, for `e`
up to the current epoch, constant afterwards). -/
structure St (ι : Type*) where
  P : ℕ → Finset ι
  Ch : ℕ → ι → ℝ

/-- The observation list: the pool in slot order, or nothing if the pool overflows the `S` slots. -/
noncomputable def obs (ord : Finset ι → List ι) (Q : Finset ι) : List ι := if Q.card ≤ S then ord Q else []

variable (lev : ℕ → ℕ)

/-- The process with slot order `ord`, sampling bits `ωs`, filter bits `φ` and slot draws `y`. -/
noncomputable def runO (ord : Finset ι → List ι) (ωs : ι → Bool) (φ : ℕ → ℕ → Fin K → ι → Bool)
    (y : ℕ → ℕ) : ℕ → St ι
  | 0 => ⟨fun _ => ∅, fun _ _ => 0⟩
  | a + 1 =>
    let s := runO ord ωs φ y a
    let start := Function.update s.P 0 (s.P 0 ∪ newAt E ωs a)
    let Ch' : ℕ → ι → ℝ := fun e x =>
      if e ≤ a then s.Ch e x else s.Ch a x + epochEst arm ℓ B S (obs S ord (members start)) y a x
    ⟨mergeUpTo E (fun x e => Ch' e x) θ R K φ a (lev a) start, Ch'⟩


/-! ### Copy-last non-interference -/

/-- In copy-last order, every slot occupied by a copy other than `c` holds the same copy as in the plain order of
the pool without `c`. -/
theorem ordLast_getElem?_eq_some (c : ι) (Q : Finset ι) (k : ℕ) {x : ι} (hx : x ≠ c) :
    (ordLast c Q)[k]? = some x ↔ (ordPlain (Q.erase c))[k]? = some x := by
  classical
  unfold ordLast ordPlain
  rw [List.getElem?_append]
  split_ifs with hk hc
  · rfl
  · have hn : ((Q.erase c).sort (· ≤ ·))[k]? = none := List.getElem?_eq_none (by omega)
    rw [hn]
    simp only [reduceCtorEq, iff_false]
    intro h
    have hm := List.mem_of_getElem? h
    simp only [List.mem_singleton] at hm
    exact hx hm
  · have hn : ((Q.erase c).sort (· ≤ ·))[k]? = none := List.getElem?_eq_none (by omega)
    simp [hn]

theorem epochEst_ordLast (c : ι) (Q : Finset ι) (y : ℕ → ℕ) (a : ℕ) {x : ι} (hx : x ≠ c) :
    epochEst arm ℓ B S (ordLast c Q) y a x = epochEst arm ℓ B S (ordPlain (Q.erase c)) y a x := by
  unfold epochEst
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases h : (ordLast c Q)[y (a * B + r)]? = some x
  · rw [if_pos h, if_pos ((ordLast_getElem?_eq_some c Q _ hx).1 h)]
  · rw [if_neg h, if_neg (fun h' => h ((ordLast_getElem?_eq_some c Q _ hx).2 h'))]

theorem members_erase (c : ι) (P P' : ℕ → Finset ι) (h : ∀ j, (P j).erase c = P' j) :
    (members P).erase c = members P' := by
  classical
  ext x
  simp only [members, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hxc, j, hj⟩; exact ⟨j, by rw [← h j]; exact Finset.mem_erase.2 ⟨hxc, hj⟩⟩
  · rintro ⟨j, hj⟩
    rw [← h j] at hj
    exact ⟨(Finset.mem_erase.1 hj).1, j, (Finset.mem_erase.1 hj).2⟩

/-- **Copy-last non-interference (pathwise), all-slots form.** Let copy `c` have all its filter bits `false` (at every
`(a, ℓ, k)`; this event has negligible probability on a long horizon, so a slot-restricted version is needed before
this can serve as a P0048 opportunity). Compare the run in
which `c` is sampled and occupies the last slot with the run in which `c` is not sampled (all other coins and all
slot draws equal). At every epoch, the sub-pools agree up to `c` itself, and every copy other than `c` has the same
estimated cover data. -/
theorem runO_erase (c : ι) (ωs ωs' : ι → Bool) (hs : AgreeOff c ωs ωs') (hs' : ωs' c = false)
    (φ φ' : ℕ → ℕ → Fin K → ι → Bool) (hφ : ∀ a ℓ k, φ a ℓ k c = false)
    (hφ' : ∀ a ℓ k, AgreeOff c (φ a ℓ k) (φ' a ℓ k)) (y : ℕ → ℕ)
    (A : ℕ) (hcap : ∀ a < A, (members (Function.update (runO E θ R K arm ℓ B S lev (ordLast c) ωs φ y a).P 0
      ((runO E θ R K arm ℓ B S lev (ordLast c) ωs φ y a).P 0 ∪ newAt E ωs a))).card ≤ S) :
    ∀ a ≤ A, (∀ j, ((runO E θ R K arm ℓ B S lev (ordLast c) ωs φ y a).P j).erase c =
        (runO E θ R K arm ℓ B S lev ordPlain ωs' φ' y a).P j) ∧
      AgreeOffC c (fun x e => (runO E θ R K arm ℓ B S lev (ordLast c) ωs φ y a).Ch e x)
        (fun x e => (runO E θ R K arm ℓ B S lev ordPlain ωs' φ' y a).Ch e x) := by
  classical
  intro a
  induction a with
  | zero => intro _; exact ⟨fun j => by simp [runO], fun x _ => rfl⟩
  | succ a ih =>
    intro haA
    obtain ⟨ihP, ihC⟩ := ih (by omega)
    set s := runO E θ R K arm ℓ B S lev (ordLast c) ωs φ y a with hs_def
    set s' := runO E θ R K arm ℓ B S lev ordPlain ωs' φ' y a with hs'_def
    have hstart : ∀ j, (Function.update s.P 0 (s.P 0 ∪ newAt E ωs a) j).erase c =
        Function.update s'.P 0 (s'.P 0 ∪ newAt E ωs' a) j := by
      intro j
      rw [erase_update]
      have hfun : (fun i => (s.P i).erase c) = s'.P := funext ihP
      rw [hfun, Finset.erase_union_distrib, ihP 0, newAt_erase E c ωs ωs' hs hs' a]
    have hmem := members_erase c _ _ hstart
    have hCh : AgreeOffC c
        (fun x e => if e ≤ a then s.Ch e x else s.Ch a x + epochEst arm ℓ B S
          (obs S (ordLast c) (members (Function.update s.P 0 (s.P 0 ∪ newAt E ωs a)))) y a x)
        (fun x e => if e ≤ a then s'.Ch e x else s'.Ch a x + epochEst arm ℓ B S
          (obs S ordPlain (members (Function.update s'.P 0 (s'.P 0 ∪ newAt E ωs' a)))) y a x) := by
      intro x hx
      funext e
      have hx' := congrFun (ihC x hx)
      simp only at hx'
      dsimp only
      split_ifs
      · exact hx' e
      · have h1 := hcap a (by omega)
        rw [← hs_def] at h1
        have h2 : (members (Function.update s'.P 0 (s'.P 0 ∪ newAt E ωs' a))).card ≤ S := by
          rw [← hmem]; exact (Finset.card_erase_le).trans h1
        rw [hx' a, obs, obs, if_pos h1, if_pos h2, epochEst_ordLast arm ℓ B S c _ y a hx, hmem]
    refine ⟨fun j => ?_, ?_⟩
    · simp only [runO]
      rw [mergeUpTo_erase_C E θ R K c hCh φ φ' hφ hφ' a (lev a)]
      congr 1
      funext i
      exact hstart i
    · intro x hx
      exact hCh x hx


/-- The cap hypothesis of `runO_erase` holds whenever there are at most `S` copies in total. -/
theorem card_members_le_of_card (hS : Fintype.card ι ≤ S) (P : ℕ → Finset ι) : (members P).card ≤ S :=
  (Finset.card_le_univ _).trans hS

/-! ### The process is P0052's process run on its own realized estimates -/

variable (ord : Finset ι → List ι) (ωs : ι → Bool) (φ : ℕ → ℕ → Fin K → ι → Bool) (y : ℕ → ℕ) (a : ℕ)

theorem runO_Ch_succ_of_le (a e : ℕ) (he : e ≤ a) :
    (runO E θ R K arm ℓ B S lev ord ωs φ y (a + 1)).Ch e = (runO E θ R K arm ℓ B S lev ord ωs φ y a).Ch e := by
  funext x
  simp only [runO, if_pos he]

/-- Estimates of past epochs are never revised. -/
theorem runO_Ch_stable (e : ℕ) : ∀ b, e ≤ b →
    (runO E θ R K arm ℓ B S lev ord ωs φ y b).Ch e = (runO E θ R K arm ℓ B S lev ord ωs φ y e).Ch e := by
  intro b hb
  induction b, hb using Nat.le_induction with
  | base => rfl
  | succ b hb ih => rw [runO_Ch_succ_of_le, ih]; exact hb

/-- Every copy present after `a` epochs entered before epoch `a`. -/
theorem runO_entry_lt : ∀ a j x, x ∈ (runO E θ R K arm ℓ B S lev ord ωs φ y a).P j → E x < a := by
  classical
  intro a
  induction a with
  | zero => intro j x hx; simp [runO] at hx
  | succ a ih =>
    intro j x hx
    simp only [runO] at hx
    obtain ⟨j', hj'⟩ := Pool.P0061.inP_mergeUpTo E _ θ R K (lev a) ⟨j, hx⟩
    by_cases h0 : j' = 0
    · subst h0
      simp only [Function.update_self, Finset.mem_union] at hj'
      rcases hj' with h | h
      · exact Nat.lt_succ_of_lt (ih 0 x h)
      · simp only [newAt, Finset.mem_filter] at h; omega
    · rw [Function.update_of_ne h0] at hj'
      exact Nat.lt_succ_of_lt (ih j' x hj')

/-- The realized estimated cover data: `Cfin x e` is the estimate of `x` over epochs `< e`. -/
noncomputable def Cfin (x : ι) (e : ℕ) : ℝ := (runO E θ R K arm ℓ B S lev ord ωs φ y e).Ch e x

/-- Copies in a stage of a merge sweep were in its start pools. -/
theorem stage_inP {C : ι → ℕ → ℝ} {P : ℕ → Finset ι} (m j : ℕ) (x : ι)
    (h : x ∈ stage E C θ R K φ a P m j) : Pool.P0061.InP P x := by
  cases m with
  | zero => exact ⟨j, h⟩
  | succ m => exact Pool.P0061.inP_mergeUpTo E C θ R K m ⟨j, h⟩

/-- **Bridge to P0052.** The one-free-query process is P0052's sub-pool process, run with its own realized estimated
cover data `Cfin` (for any slot order). So deterministic single-run P0052 lemmas (e.g. `pools_card_le`, under its
good-run hypothesis) apply with `C := Cfin`, with conclusions in ESTIMATED losses. Certificate transfer (P0061)
needs a variant for cover data that agree only off the copy, plus concentration; it is not given here. -/
theorem runO_eq_pools : ∀ a, (runO E θ R K arm ℓ B S lev ord ωs φ y a).P =
    pools E (Cfin E θ R K arm ℓ B S lev ord ωs φ y) θ R K lev ωs φ a := by
  classical
  intro a
  induction a with
  | zero => rfl
  | succ a ih =>
    show mergeUpTo E _ θ R K φ a (lev a) _ = mergeUpTo E _ θ R K φ a (lev a) _
    rw [ih]
    apply Pool.P0068.mergeUpTo_congr_bp θ R K φ a
    intro m' _ f hf e₁ he₁ e₂ he₂ hle hle'
    -- every point of the breakpoint set is ≤ a + 1
    have hfE : ∀ g, Pool.P0061.InP (Function.update (pools E (Cfin E θ R K arm ℓ B S lev ord ωs φ y) θ R K lev ωs φ a) 0
        (pools E (Cfin E θ R K arm ℓ B S lev ord ωs φ y) θ R K lev ωs φ a 0 ∪ newAt E ωs a)) g → E g ≤ a := by
      intro g ⟨j, hj⟩
      by_cases h0 : j = 0
      · subst h0
        simp only [Function.update_self, Finset.mem_union] at hj
        rcases hj with h | h
        · rw [← ih] at h; exact (runO_entry_lt E θ R K arm ℓ B S lev ord ωs φ y a 0 g h).le
        · simp only [newAt, Finset.mem_filter] at h; omega
      · rw [Function.update_of_ne h0] at hj
        rw [← ih] at hj; exact (runO_entry_lt E θ R K arm ℓ B S lev ord ωs φ y a j g hj).le
    have hle₂ : e₂ ≤ a + 1 := by
      rcases he₂ with h | ⟨g, hg, rfl⟩
      · omega
      · rcases Finset.mem_union.1 hg with h | h
        · exact (hfE g (stage_inP E θ R K φ a _ _ _ h)).trans (Nat.le_succ a)
        · exact (hfE g (stage_inP E θ R K φ a _ _ _ h)).trans (Nat.le_succ a)
    have hle₁ : e₁ ≤ a + 1 := hle'.trans hle₂
    have key : ∀ e ≤ a + 1, ∀ x, (runO E θ R K arm ℓ B S lev ord ωs φ y (a + 1)).Ch e x =
        Cfin E θ R K arm ℓ B S lev ord ωs φ y x e := by
      intro e he x
      unfold Cfin
      rw [runO_Ch_stable E θ R K arm ℓ B S lev ord ωs φ y e (a + 1) he]
    simp only [Lint]
    rw [← key e₁ hle₁, ← key e₂ hle₂]
    simp only [runO, ih]


/-! ### Slot-draw locality and the explicit form of an adapted relabeling -/

/-- The state after `a` epochs reads the slot draws only at rounds `< a·B`. -/
theorem runO_ylocal (y y' : ℕ → ℕ) : ∀ a, (∀ u < a * B, y u = y' u) →
    runO E θ R K arm ℓ B S lev ord ωs φ y a = runO E θ R K arm ℓ B S lev ord ωs φ y' a := by
  intro a
  induction a with
  | zero => intro _; rfl
  | succ a ih =>
    intro h
    have h' : ∀ u < a * B, y u = y' u := fun u hu => h u (by nlinarith [Nat.le_succ a])
    have hE : ∀ (L : List ι) (x : ι), epochEst arm ℓ B S L y a x = epochEst arm ℓ B S L y' a x := by
      intro L x
      unfold epochEst
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [h (a * B + r) (by rw [Finset.mem_range] at hr; nlinarith)]
    simp only [runO, ih h', hE]

/-- Prefix of a coin vector. -/
def pre {Y : Type*} {T : ℕ} (ω : Fin T → Y) (u : ℕ) (hu : u ≤ T) : Fin u → Y :=
  fun v => ω ⟨v, lt_of_lt_of_le v.2 hu⟩

theorem relabel_apply {Y : Type*} (σ : (u : ℕ) → (Fin u → Y) → Equiv.Perm Y) :
    ∀ (T : ℕ) (ω : Fin T → Y) (u : Fin T),
      Pool.P0070.relabel σ T ω u = σ u (pre ω u u.2.le) (ω u) := by
  intro T
  induction T with
  | zero => intro ω u; exact u.elim0
  | succ T ih =>
    intro ω u
    simp only [Pool.P0070.relabel]
    by_cases hu : (u : ℕ) < T
    · have : u = Fin.castSucc ⟨u, hu⟩ := rfl
      rw [this, Fin.snoc_castSucc, ih]
      rfl
    · have : u = Fin.last T := by ext; simp; omega
      subst this
      rw [Fin.snoc_last]
      rfl


/-! ### Occupancies of the two slot orders are compatible -/

/-- Occupancy of the `S` slots by a list. -/
def occ (L : List ι) : Fin S → Option ι := fun k => L[(k : ℕ)]?

theorem occ_compat_of_perm (L M : List ι) (hL : L.Nodup) (hM : M.Nodup) (hLS : L.length ≤ S)
    (hMS : M.length ≤ S) (hmem : ∀ x, x ∈ L ↔ x ∈ M) : Pool.P0070.Compat (occ S L) (occ S M) := by
  have inj : ∀ (N : List ι), N.Nodup → ∀ (k k' : Fin S) (x : ι), occ S N k = some x → occ S N k' = some x →
      k = k' := by
    intro N hN k k' x hk hk'
    simp only [occ, List.getElem?_eq_some_iff] at hk hk'
    obtain ⟨h1, h2⟩ := hk
    obtain ⟨h1', h2'⟩ := hk'
    exact Fin.ext ((hN.getElem_inj_iff).1 (h2.trans h2'.symm))
  have occs : ∀ (N : List ι), N.length ≤ S → ∀ x, (∃ k, occ S N k = some x) ↔ x ∈ N := by
    intro N hNS x
    constructor
    · rintro ⟨k, hk⟩; exact List.mem_of_getElem? hk
    · intro hx
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      exact ⟨⟨i, lt_of_lt_of_le hi hNS⟩, by simp [occ, hi]⟩
  exact ⟨inj L hL, inj M hM, fun x => by rw [occs L hLS, occs M hMS, hmem]⟩

theorem ordPlain_nodup (Q : Finset ι) : (ordPlain Q).Nodup := Finset.sort_nodup _ _

theorem mem_ordPlain (Q : Finset ι) (x : ι) : x ∈ ordPlain Q ↔ x ∈ Q := Finset.mem_sort _

theorem mem_ordLast (c : ι) (Q : Finset ι) (x : ι) : x ∈ ordLast c Q ↔ x ∈ Q := by
  classical
  unfold ordLast
  rw [List.mem_append, Finset.mem_sort, Finset.mem_erase]
  split_ifs with hc
  · simp only [List.mem_singleton]
    constructor
    · rintro (⟨_, h⟩ | rfl); exacts [h, hc]
    · intro hx; by_cases h : x = c
      · exact Or.inr h
      · exact Or.inl ⟨h, hx⟩
  · simp only [List.not_mem_nil, or_false]
    constructor
    · exact fun h => h.2
    · intro hx; exact ⟨fun h => hc (h ▸ hx), hx⟩

theorem ordLast_nodup (c : ι) (Q : Finset ι) : (ordLast c Q).Nodup := by
  classical
  unfold ordLast
  rw [List.nodup_append]
  refine ⟨Finset.sort_nodup _ _, by split_ifs <;> simp, ?_⟩
  intro a ha b hb
  split_ifs at hb with hc
  · simp only [List.mem_singleton] at hb
    subst hb
    rw [Finset.mem_sort, Finset.mem_erase] at ha
    exact ha.1
  · simp at hb

theorem length_ordPlain (Q : Finset ι) : (ordPlain Q).length = Q.card := Finset.length_sort _

theorem length_ordLast (c : ι) (Q : Finset ι) : (ordLast c Q).length = Q.card := by
  classical
  unfold ordLast
  rw [List.length_append, Finset.length_sort]
  split_ifs with hc
  · rw [Finset.card_erase_of_mem hc]; simp; have := Finset.card_pos.2 ⟨c, hc⟩; omega
  · rw [Finset.erase_eq_of_notMem hc]; simp

theorem compat_obs (c : ι) (Q : Finset ι) :
    Pool.P0070.Compat (occ S (obs S (ordLast c) Q)) (occ S (obs S ordPlain Q)) := by
  unfold obs
  split_ifs with hQ
  · exact occ_compat_of_perm S _ _ (ordLast_nodup c Q) (ordPlain_nodup Q)
      (by rw [length_ordLast]; exact hQ) (by rw [length_ordPlain]; exact hQ)
      (fun x => by rw [mem_ordLast, mem_ordPlain])
  · exact occ_compat_of_perm S [] [] List.nodup_nil List.nodup_nil (by simp) (by simp) (fun _ => Iff.rfl)


/-! ### Unbiasedness of one round's observation -/

/-- **One round is unbiased.** For a duplicate-free slot list of length `≤ S`, averaging the increment
`S · v · 1[slot k holds x]` over a uniform slot `k` gives `v` if `x` occupies a slot and `0` otherwise. -/
theorem mean_round (L : List ι) (hL : L.Nodup) (hLS : L.length ≤ S) (x : ι) (v : ℝ) :
    ∑ k : Fin S, (1 / (S : ℝ)) * (if L[(k : ℕ)]? = some x then (S : ℝ) * v else 0) =
      if x ∈ L then v else 0 := by
  classical
  split_ifs with hx
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have hiS : i < S := lt_of_lt_of_le hi hLS
    have hS : (S : ℝ) ≠ 0 := by have : 0 < S := lt_of_le_of_lt (Nat.zero_le i) hiS; positivity
    rw [Finset.sum_eq_single ⟨i, hiS⟩]
    · simp only [List.getElem?_eq_getElem hi, if_true]; field_simp
    · intro k _ hk
      rw [if_neg]; · simp
      intro h
      rw [List.getElem?_eq_some_iff] at h
      obtain ⟨hk', h⟩ := h
      exact hk (Fin.ext ((hL.getElem_inj_iff).1 h))
    · simp
  · refine Finset.sum_eq_zero fun k _ => ?_
    rw [if_neg]; · simp
    intro h; exact hx (List.mem_of_getElem? h)

/-! ### The actual (entry-order) run and the copy-last run have the same law -/

/-- The slot permutation that turns plain order into copy-last order for the pool `Q`. -/
noncomputable def tau (c : ι) (Q : Finset ι) : Equiv.Perm (Fin S) :=
  Classical.choose (Pool.P0070.exists_perm _ _ (compat_obs S c Q))

theorem tau_spec (c : ι) (Q : Finset ι) (k : Fin S) :
    occ S (obs S (ordLast c) Q) (tau S c Q k) = occ S (obs S ordPlain Q) k :=
  Classical.choose_spec (Pool.P0070.exists_perm _ _ (compat_obs S c Q)) k

/-- Start pools of a state at epoch `a`. -/
noncomputable def startOf (st : St ι) (a : ℕ) : ℕ → Finset ι :=
  Function.update st.P 0 (st.P 0 ∪ newAt E ωs a)

/-- Finite slot draws, extended by `0` to all rounds. -/
def ext {T : ℕ} (ω : Fin T → Fin S) : ℕ → ℕ := fun u => if h : u < T then (ω ⟨u, h⟩ : ℕ) else 0

/-- The adapted relabeling: at round `u`, the permutation `tau` of the plain run's start pool at epoch `u / B`,
as computed from the draws before `u`. -/
noncomputable def sig (c : ι) (u : ℕ) (p : Fin u → Fin S) : Equiv.Perm (Fin S) :=
  tau S c (members (startOf E ωs (runO E θ R K arm ℓ B S lev ordPlain ωs φ (ext S p) (u / B)) (u / B)))

/-- **Pathwise coupling.** The plain-order run on draws `ω` is the copy-last run on the relabeled draws. -/
theorem runO_relabel (c : ι) (T : ℕ) (ω : Fin T → Fin S) : ∀ a, a * B ≤ T →
    runO E θ R K arm ℓ B S lev ordPlain ωs φ (ext S ω) a =
      runO E θ R K arm ℓ B S lev (ordLast c) ωs φ
        (ext S (Pool.P0070.relabel (sig E θ R K arm ℓ B S lev ωs φ c) T ω)) a := by
  intro a
  induction a with
  | zero => intro _; rfl
  | succ a ih =>
    intro haT
    have ih' := ih (by nlinarith [Nat.le_succ a])
    simp only [runO]
    rw [← ih']
    set st := runO E θ R K arm ℓ B S lev ordPlain ωs φ (ext S ω) a with hst
    set Q := members (Function.update st.P 0 (st.P 0 ∪ newAt E ωs a)) with hQ
    have hE : ∀ x, epochEst arm ℓ B S (obs S ordPlain Q) (ext S ω) a x =
        epochEst arm ℓ B S (obs S (ordLast c) Q)
          (ext S (Pool.P0070.relabel (sig E θ R K arm ℓ B S lev ωs φ c) T ω)) a x := by
      intro x
      unfold epochEst
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [Finset.mem_range] at hr
      have huT : a * B + r < T := by nlinarith
      have hdiv : (a * B + r) / B = a := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < B), Nat.div_eq_of_lt hr, zero_add]
      have hrel := relabel_apply (sig E θ R K arm ℓ B S lev ωs φ c) T ω ⟨a * B + r, huT⟩
      have hloc : runO E θ R K arm ℓ B S lev ordPlain ωs φ (ext S (pre ω (a * B + r) huT.le)) a = st := by
        rw [hst]
        apply runO_ylocal
        intro v hv
        have hv' : v < a * B + r := by omega
        have hvT : v < T := by omega
        simp [ext, pre, hv', hvT]
      have hsig : sig E θ R K arm ℓ B S lev ωs φ c (a * B + r) (pre ω (a * B + r) huT.le) = tau S c Q := by
        unfold sig
        rw [hdiv, hloc]
        rfl
      simp only [ext, dif_pos huT]
      rw [hrel, hsig]
      have := tau_spec S c Q (ω ⟨a * B + r, huT⟩)
      simp only [occ] at this
      rw [this]
    simp only [hE]

/-- **The law step.** With slot draws uniform on the `S` slots, the plain-order (actual) run and the copy-last run
have the same law of the state after `A` epochs, for any designated copy `c`, any sampling and filter bits. -/
theorem sum_runO_order (c : ι) (A : ℕ) (f : St ι → ℝ) :
    ∑ ω : Fin (A * B) → Fin S, Pool.P0070.wR (fun _ => (1 : ℝ) / S) ω *
        f (runO E θ R K arm ℓ B S lev ordPlain ωs φ (ext S ω) A) =
      ∑ ω : Fin (A * B) → Fin S, Pool.P0070.wR (fun _ => (1 : ℝ) / S) ω *
        f (runO E θ R K arm ℓ B S lev (ordLast c) ωs φ (ext S ω) A) := by
  simp_rw [runO_relabel E θ R K arm ℓ B S lev ωs φ c (A * B) _ A le_rfl]
  exact Pool.P0070.sum_relabel (fun _ => (1 : ℝ) / S) (sig E θ R K arm ℓ B S lev ωs φ c)
    (fun _ _ _ => rfl) (A * B) (fun ω => f (runO E θ R K arm ℓ B S lev (ordLast c) ωs φ (ext S ω) A))



end Pool.P0088
