import Pool.P0196.Probing
import Pool.P0198.Interval
import Pool.P0083.Congr
import Pool.P0111.FOLaw

open Finset Pool.P0001 Pool.P0050 Pool.P0181

namespace Pool.P0204

/-- `o` **places** `V`: every element of `V` sits at exactly one position and nothing else is placed. -/
def Places {S : ℕ} {ι : Type} (o : Fin S → Option ι) (V : Finset ι) : Prop :=
  (∀ y y' x, o y = some x → o y' = some x → y = y') ∧ ∀ x, (∃ y, o y = some x) ↔ x ∈ V

/-- The list layout of a duplicate-free list that fits places its elements. -/
theorem places_listOcc {S : ℕ} {ι : Type} [DecidableEq ι] (Lst : List ι) (hn : Lst.Nodup) (hl : Lst.length ≤ S) :
    Places (Pool.P0111.listOcc S Lst) Lst.toFinset := by
  refine ⟨fun y y' x hy hy' => ?_, fun x => ?_⟩
  · obtain ⟨a, ha⟩ := Pool.P0111.listOcc_eq_some hy
    obtain ⟨b, hb⟩ := Pool.P0111.listOcc_eq_some hy'
    exact Fin.ext ((hn.getElem_inj_iff).mp (ha.trans hb.symm))
  · rw [List.mem_toFinset]
    refine ⟨fun ⟨y, hy⟩ => ?_, fun hx => ?_⟩
    · obtain ⟨a, ha⟩ := Pool.P0111.listOcc_eq_some hy; exact ha ▸ List.getElem_mem a
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      exact ⟨⟨i, by omega⟩, by simp [Pool.P0111.listOcc, hi]⟩

/-- The capped entry-order layout places every member set that fits. -/
theorem places_capSort {S : ℕ} {ι : Type} [LinearOrder ι] (V : Finset ι) (hV : V.card ≤ S) :
    Places (Pool.P0111.capOcc S (Pool.P0095.occSort S) V) V := by
  have e : Pool.P0111.capOcc S (Pool.P0095.occSort S) V = Pool.P0111.listOcc S (V.sort (· ≤ ·)) := by
    funext y; simp only [Pool.P0111.capOcc, if_pos hV, Pool.P0095.occSort, Pool.P0111.listOcc]
  rw [e]
  have h := places_listOcc (S := S) (V.sort (· ≤ ·)) (Finset.sort_nodup _ _) (by rw [Finset.length_sort]; exact hV)
  rwa [Finset.sort_toFinset] at h

variable {n : ℕ} {ι : Type} [LinearOrder ι] [Fintype ι] (P : Par n ι) (ℓ : LossSeq n)
  (ωs : ι → Bool) (φ : ℕ → ℕ → ℕ → Fin P.K → ι → Bool)

/-- **One slot per active member (P0196's `hplace`).** If at round `t` the layout places the start-pool members,
each active member holds exactly one slot position and nothing else holds one. -/
theorem nSlots_eq (ω : ℕ → RC P) (t : ℕ)
    (hpl : Places (P.occ (Pool.P0095.members P.D P.Lv (sp P ℓ ω ωs φ t)))
      (Pool.P0095.members P.D P.Lv (sp P ℓ ω ωs φ t))) (x : ι) :
    Pool.P0196.nSlots P ℓ ωs φ ω t x = if x ∈ active P ℓ ω ωs φ t then 1 else 0 := by
  classical
  set V := Pool.P0095.members P.D P.Lv (sp P ℓ ω ωs φ t) with hV
  have hocc : ∀ y, (P.isSlot y = true ∧ occAt P ℓ ωs φ ω t y = some x) ↔
      (P.occ V y = some x ∧ x ∉ (pool P ℓ ω ωs φ t).aux) := by
    intro y
    unfold occAt
    rw [← hV]
    constructor
    · rintro ⟨-, h⟩
      rcases hc : P.occ V y with _ | z
      · rw [hc] at h; simp at h
      · rw [hc] at h
        simp only at h
        split_ifs at h with hz
        cases h
        exact ⟨rfl, hz⟩
    · rintro ⟨h1, h2⟩
      refine ⟨P.occ_slot V y x h1, ?_⟩
      rw [h1]; simp [h2]
  unfold Pool.P0196.nSlots
  rw [Finset.filter_congr (fun y _ => hocc y)]
  unfold active
  rw [← hV]
  by_cases hx : x ∈ V \ (pool P ℓ ω ωs φ t).aux
  · rw [if_pos hx]
    rw [Finset.mem_sdiff] at hx
    obtain ⟨y0, hy0⟩ := (hpl.2 x).2 hx.1
    rw [Finset.card_eq_one]
    refine ⟨y0, ?_⟩
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨h, -⟩; exact hpl.1 y y0 x h hy0
    · rintro rfl; exact ⟨hy0, hx.2⟩
  · rw [if_neg hx]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro y - ⟨h1, h2⟩
    exact hx (Finset.mem_sdiff.mpr ⟨P.occ_mem V y x h1, h2⟩)

variable (hD : 0 < P.D) (hLv : 0 < P.Lv) (hlev : ∀ r a, P.lev r a + 1 < P.Lv)
include hD hLv hlev

/-- Every active member was sampled. -/
theorem sampled_of_active (ω : ℕ → RC P) {t : ℕ} {x : ι} (h : x ∈ active P ℓ ω ωs φ t) : ωs x = true := by
  unfold active at h
  rw [Finset.mem_sdiff, Pool.P0198.mem_members_iff P ℓ ω ωs φ hD hLv hlev] at h
  obtain ⟨⟨r, l, h⟩, -⟩ := h
  unfold sp at h
  refine Pool.P0083.mem_startPools_sampled P.E P.thr0 P.D P.Lv P.Bt ωs t _ (fun r l x hx => ?_) r l x h
  rw [Pool.P0198.pool_pools_eq] at hx
  exact Pool.P0083.mem_tpools_sampled P.E P.thr0 P.θ P.R P.K P.D P.Lv P.Bt P.lev _ ωs φ t r l x hx

/-- The members ever active before `T` are sampled copies entering before `T`. -/
theorem everActive_sub (ω : ℕ → RC P) (T : ℕ) :
    univ.filter (fun x => ∃ t < T, x ∈ active P ℓ ω ωs φ t)
      ⊆ univ.filter (fun x => ωs x = true ∧ P.E x < T) := by
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  obtain ⟨t, ht, ha⟩ := hx
  exact ⟨sampled_of_active P ℓ ωs φ hD hLv hlev ω ha,
    lt_of_le_of_lt (Pool.P0198.E_le_of_active P ℓ ω ωs φ hD hLv hlev ha) ht⟩

/-- **Probing term with placement and intervals discharged.** If the layout places the start-pool members at every
round `< T` (no overflow) and the concentration bound holds at the checks of every ever-active member, then the
probing sum over `T` rounds is at most `(Λb + W + Bmin)·#{sampled copies entering before T}`. -/
theorem probe_total_le_sampled (ω : ℕ → RC P) (T : ℕ) (hB : 0 < P.Bmin) (Λb W : ℝ)
    (hM : 0 ≤ Λb + W) (hΛ : ∀ x c, P.Λ x c ≤ Λb)
    (hpl : ∀ t < T, Places (P.occ (Pool.P0095.members P.D P.Lv (sp P ℓ ω ωs φ t)))
      (Pool.P0095.members P.D P.Lv (sp P ℓ ω ωs φ t)))
    (hconc : ∀ x, (∃ t < T, x ∈ active P ℓ ω ωs φ t) → ∀ m, P.E x < m → m < T →
      (∀ t, P.E x ≤ t → t < m → x ∈ active P ℓ ω ωs φ t) → P.Bmin ∣ m →
      ∑ t ∈ Ico (P.E x) m, (((ℓ t (P.arm x)).toNat : ℝ) - bPol P ℓ ω t)
        ≤ Pool.P0196.estGap P ℓ ωs φ ω x m + W) :
    ∑ t ∈ range T, ∑ y : Fin P.S, Pool.P0187.probeVal P ℓ ωs φ ω t y
      ≤ (Λb + W + P.Bmin) * ((univ.filter (fun x => ωs x = true ∧ P.E x < T)).card : ℝ) := by
  classical
  have hint := fun x hx => Pool.P0198.active_interval P ℓ ω ωs φ hD hLv hlev T x hx
  let b : ι → ℕ := fun x => if hx : ∃ t < T, x ∈ active P ℓ ω ωs φ t then (hint x hx).choose else T
  have hbspec : ∀ x (hx : ∃ t < T, x ∈ active P ℓ ω ωs φ t), P.E x ≤ b x ∧ b x ≤ T ∧
      ∀ t < T, (x ∈ active P ℓ ω ωs φ t ↔ P.E x ≤ t ∧ t < b x) := by
    intro x hx
    simp only [b, dif_pos hx]
    exact (hint x hx).choose_spec
  have h := Pool.P0196.probe_total_le_count P ℓ ωs φ ω T b hB Λb W hM
    (fun t ht x => nSlots_eq P ℓ ωs φ ω t (hpl t ht) x)
    (fun x hx => (hbspec x hx).2.1) (fun x hx => (hbspec x hx).1) (fun x hx => (hbspec x hx).2.2)
    (fun x _ c _ _ => hΛ x c)
    (fun x hx m h1 h2 h3 => hconc x hx m h1 (lt_of_lt_of_le h2 (hbspec x hx).2.1)
      (fun t ht1 ht2 => ((hbspec x hx).2.2 t (by have := (hbspec x hx).2.1; omega)).2 ⟨ht1, by omega⟩) h3)
  have hB' : (0 : ℝ) ≤ Λb + W + P.Bmin := by have : (0 : ℝ) ≤ P.Bmin := Nat.cast_nonneg _; linarith
  refine h.trans (mul_le_mul_of_nonneg_left ?_ hB')
  exact_mod_cast Finset.card_le_card (everActive_sub P ℓ ωs φ hD hLv hlev ω T)

end Pool.P0204
