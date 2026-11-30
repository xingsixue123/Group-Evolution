import Pool.P0204.Conc
import Pool.P0156.ZRun
import Pool.P0073.Prob
import Pool.P0046.Coins

open Finset Pool.P0001 Pool.P0050 Pool.P0181 Pool.P0204

namespace Pool.P0213

/-! ### Marginal of one bit of a slot-indexed array -/

theorem bw2_marg {σ κ : Type} [Fintype σ] [Fintype κ] [DecidableEq σ] [DecidableEq κ]
    (q : σ → κ → ℝ) (s : σ) (c : κ) :
    ∑ ω : σ → κ → Bool, Pool.P0046.bw2 q ω * (if ω s c then (1 : ℝ) else 0) = q s c := by
  have h := Pool.P0046.bE_ind (fun p : σ × κ => q p.1 p.2) (s, c)
  unfold Pool.P0046.bE at h
  rw [← h, ← (Equiv.curry σ κ Bool).sum_comp]
  refine Finset.sum_congr rfl fun w _ => ?_
  congr 1
  unfold Pool.P0046.bw2 Pool.P0046.bw
  rw [← Finset.univ_product_univ, Finset.prod_product]
  rfl

variable {n : ℕ} {ι : Type} [LinearOrder ι] [Fintype ι] (P : Par n ι) (ℓ : LossSeq n)

/-- **Expected number of sampled copies entering before `T`** under P0073's coin array (`T ≤ NE`). -/
theorem expect_sampled {NE Lt : ℕ} (ps p : ℝ) (T : ℕ) (hT : T ≤ NE) :
    ∑ ω2 : Pool.P0073.SlotT NE P.D Lt P.K → ι → Bool, Pool.P0046.bw2 (Pool.P0073.qOfT P.K P.D ps p) ω2 *
        ((univ.filter (fun x => Pool.P0073.ωsOfT P.E P.K P.D ω2 x = true ∧ P.E x < T)).card : ℝ)
      = ps * ((univ.filter (fun x => P.E x < T)).card : ℝ) := by
  have hone : ∀ x, P.E x < T → ∑ ω2 : Pool.P0073.SlotT NE P.D Lt P.K → ι → Bool,
      Pool.P0046.bw2 (Pool.P0073.qOfT P.K P.D ps p) ω2 *
        (if Pool.P0073.ωsOfT P.E P.K P.D ω2 x = true then (1 : ℝ) else 0) = ps := by
    intro x hx
    have hN : P.E x < NE := by omega
    have := bw2_marg (Pool.P0073.qOfT (ι := ι) P.K P.D (NE := NE) (Lt := Lt) ps p) (Sum.inl ⟨P.E x, hN⟩) x
    simp only [Pool.P0073.qOfT] at this
    refine Eq.trans (Finset.sum_congr rfl fun ω2 _ => ?_) this
    simp only [Pool.P0073.ωsOfT, dif_pos hN]
  have hx : ∀ x, ∑ ω2 : Pool.P0073.SlotT NE P.D Lt P.K → ι → Bool,
      Pool.P0046.bw2 (Pool.P0073.qOfT P.K P.D ps p) ω2 *
        (if Pool.P0073.ωsOfT P.E P.K P.D ω2 x = true ∧ P.E x < T then (1 : ℝ) else 0)
        = if P.E x < T then ps else 0 := by
    intro x
    by_cases h : P.E x < T
    · simp only [h, and_true, if_true]; exact hone x h
    · simp [h]
  have e1 : ∀ ω2 : Pool.P0073.SlotT NE P.D Lt P.K → ι → Bool,
      ((univ.filter (fun x => Pool.P0073.ωsOfT P.E P.K P.D ω2 x = true ∧ P.E x < T)).card : ℝ)
        = ∑ x, if Pool.P0073.ωsOfT P.E P.K P.D ω2 x = true ∧ P.E x < T then (1 : ℝ) else 0 := by
    intro ω2; rw [Finset.card_filter]; push_cast; rfl
  simp only [e1, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [hx]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

variable (ωs : ι → Bool) (φ : ℕ → ℕ → ℕ → Fin P.K → ι → Bool)

/-- A layout that places every set of at most `m` members gives the fit event when the members fit. -/
theorem fit_of_card (m : ℕ) (hlay : ∀ V : Finset ι, V.card ≤ m → Places (P.occ V) V) (ω : ℕ → RC P) (T : ℕ)
    (h : ∀ t < T, (Pool.P0095.members P.D P.Lv (sp P ℓ ω ωs φ t)).card ≤ m) : Fit P ℓ ωs φ T ω :=
  fun t ht => hlay _ (h t ht)

/-- **Layouts are limited by the slot positions.** If P0181's layout places a member set `V`, then `V` has at most as
many elements as there are slot positions (`occ_slot`: members sit on slot positions only, one each). So `hlay` below
with `m` members forces at least `min m |ι|` slot positions, and with `hsize_of_sizes` the slot positions (not `S`)
must number at least P0109's member bound whenever `|ι|` exceeds it. -/
theorem card_le_slots (V : Finset ι) (h : Places (P.occ V) V) :
    V.card ≤ (univ.filter fun y : Fin P.S => P.isSlot y = true).card := by
  have hsub : V.image some ⊆ (univ.filter fun y : Fin P.S => P.isSlot y = true).image (P.occ V) := by
    intro o ho
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ho
    obtain ⟨y, hy⟩ := (h.2 x).2 hx
    exact Finset.mem_image.2 ⟨y, Finset.mem_filter.2 ⟨Finset.mem_univ _, P.occ_slot V y x hy⟩, hy⟩
  calc V.card = (V.image some).card := (Finset.card_image_of_injective _ (Option.some_injective _)).symm
    _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_image_le

theorem probeVal_congr {ω ω' : ℕ → RC P} (u : ℕ) (h : Agree P ω ω' u) (y : Fin P.S) :
    Pool.P0187.probeVal P ℓ ωs φ ω u y = Pool.P0187.probeVal P ℓ ωs φ ω' u y := by
  unfold Pool.P0187.probeVal occAt
  rw [sp_congr ωs φ u h, pool_congr ωs φ u h, bPol_congr' P ℓ u h]

/-! ### Horizon marginalization (P0187's per-round form) -/

section Marg

variable (hS : 0 < P.S) (hN : 0 < P.N) (rc0 : RC P)
include hS hN

/-- A quantity reading only the coins before round `u` has the same expectation over prefixes of any length
`T ≥ u`. -/
theorem expect_marg (g : (ℕ → RC P) → ℝ) {u : ℕ} (hg : ∀ ω ω', Agree P ω ω' u → g ω = g ω') :
    ∀ T, u ≤ T → Pool.P0129.expect (Pool.P0187.nu P hS hN) T (fun ω => g (Pool.P0187.ext P rc0 ω))
      = Pool.P0129.expect (Pool.P0187.nu P hS hN) u (fun ω => g (Pool.P0187.ext P rc0 ω)) := by
  intro T hT
  induction T, hT using Nat.le_induction with
  | base => rfl
  | succ T hT ih =>
    rw [← ih]
    unfold Pool.P0129.expect
    rw [Pool.P0050.sum_split, Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ => ?_
    have : ∀ z : RC P, g (Pool.P0187.ext P rc0 (Fin.snoc ω z : Fin (T + 1) → RC P)) = g (Pool.P0187.ext P rc0 ω) :=
      fun z => hg _ _ ((ext_snoc_lt' P rc0 ω z).mono hT)
    simp only [Pool.P0092.wgt_snoc, this]
    rw [← Finset.sum_mul, ← Finset.mul_sum, Pool.P0092.sum_toReal_one, mul_one]

/-- **P0187's probing term equals the horizon expectation of the probing sum.** -/
theorem probe_term_eq (T : ℕ) :
    ∑ t ∈ range T, Pool.P0129.expect (Pool.P0187.nu P hS hN) t (fun ω' =>
        (1 / (P.S : ℝ)) * ∑ y : Fin P.S, Pool.P0187.probeVal P ℓ ωs φ (Pool.P0187.ext P rc0 ω') t y)
      = (1 / (P.S : ℝ)) * Pool.P0129.expect (Pool.P0187.nu P hS hN) T (fun ω =>
        ∑ t ∈ range T, ∑ y : Fin P.S, Pool.P0187.probeVal P ℓ ωs φ (Pool.P0187.ext P rc0 ω) t y) := by
  have hlin : Pool.P0129.expect (Pool.P0187.nu P hS hN) T (fun ω =>
      ∑ t ∈ range T, ∑ y : Fin P.S, Pool.P0187.probeVal P ℓ ωs φ (Pool.P0187.ext P rc0 ω) t y)
      = ∑ t ∈ range T, Pool.P0129.expect (Pool.P0187.nu P hS hN) T (fun ω =>
          ∑ y : Fin P.S, Pool.P0187.probeVal P ℓ ωs φ (Pool.P0187.ext P rc0 ω) t y) := by
    unfold Pool.P0129.expect
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [hlin, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [expect_marg P hS hN rc0 (fun ω => ∑ y : Fin P.S, Pool.P0187.probeVal P ℓ ωs φ ω t y)
    (fun ω ω' h => Finset.sum_congr rfl fun y _ => probeVal_congr P ℓ ωs φ t h y) T
    (Finset.mem_range.mp ht).le]
  unfold Pool.P0129.expect
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun ω _ => by ring

end Marg

/-! ### The probing term averaged over all coins -/

section Full

variable (hS : 0 < P.S) (hN : 0 < P.N) (rc0 : RC P)

theorem bw2_nonneg {σ κ : Type} [Fintype σ] [Fintype κ] {q : σ → κ → ℝ} (hq : ∀ s c, 0 ≤ q s c ∧ q s c ≤ 1)
    (ω : σ → κ → Bool) : 0 ≤ Pool.P0046.bw2 q ω :=
  Finset.prod_nonneg fun s _ => Finset.prod_nonneg fun c _ => by
    split_ifs
    · exact (hq s c).1
    · linarith [(hq s c).2]

open Classical in
include hS hN in
/-- **The probing term of P0181's process averaged over all coins (P0166's C9, probing part).** Sampling and filter
bits are read from P0073's coin array (sampling probability `ps`, filter probability `p`), round coins are i.i.d.
with law `nu`. If the layout places every set of at most `m` members and, for every round-coin path, the start-pool
member sets before `T` exceed `m` with probability at most `δ` over the array (`hsize`; P0156 supplies it, see
`hsize_of_sizes`), then the expected probing sum is at most `(Λb + W + Bmin)·ps·#{x | E x < T} + S·T·(|ι|(T+1)e^{−L} + δ)`
Note: `hlay` forces at least `min(m, |ι|)` SLOT positions (`card_le_slots`). -/
theorem probe_full {NE Lt : ℕ} (ps p : ℝ) (hps : 0 ≤ ps ∧ ps ≤ 1) (hp : 0 ≤ p ∧ p ≤ 1) (T : ℕ) (hT : T ≤ NE)
    (m : ℕ) (hlay : ∀ V : Finset ι, V.card ≤ m → Places (P.occ V) V) (δ : ℝ)
    (hsize : ∀ ω : ℕ → RC P, ∑ ω2 : Pool.P0073.SlotT NE P.D Lt P.K → ι → Bool,
        Pool.P0046.bw2 (Pool.P0073.qOfT P.K P.D ps p) ω2 *
          (if ∀ t < T, (Pool.P0095.members P.D P.Lv (sp P ℓ ω (Pool.P0073.ωsOfT P.E P.K P.D ω2)
            (Pool.P0073.φOfT P.K P.D ω2) t)).card ≤ m then (0 : ℝ) else 1) ≤ δ)
    (hD : 0 < P.D) (hLv : 0 < P.Lv) (hlev : ∀ r a, P.lev r a + 1 < P.Lv)
    (hB : 0 < P.Bmin) (hLw : ∀ u x, P.Lw u x = 1) (hqc : Pool.P0189.qB P * P.cB = 1)
    (Λb : ℝ) (hΛb : 0 ≤ Λb) (hΛ : ∀ x c, P.Λ x c ≤ Λb) {L : ℝ} (hL : 0 < L) :
    ∑ ω2 : Pool.P0073.SlotT NE P.D Lt P.K → ι → Bool, Pool.P0046.bw2 (Pool.P0073.qOfT P.K P.D ps p) ω2 *
        Pool.P0129.expect (Pool.P0187.nu P hS hN) T (fun ω =>
          ∑ t ∈ range T, ∑ y : Fin P.S, Pool.P0187.probeVal P ℓ (Pool.P0073.ωsOfT P.E P.K P.D ω2)
            (Pool.P0073.φOfT P.K P.D ω2) (Pool.P0187.ext P rc0 ω) t y)
      ≤ (Λb + Wd P L T + P.Bmin) * (ps * ((univ.filter (fun x => P.E x < T)).card : ℝ))
        + (P.S : ℝ) * T * ((Fintype.card ι : ℝ) * ((T : ℝ) + 1) * Real.exp (-L) + δ) := by
  set q := Pool.P0073.qOfT (ι := ι) P.K P.D (NE := NE) (Lt := Lt) ps p
  have hq : ∀ s c, 0 ≤ q s c ∧ q s c ≤ 1 := by
    intro s c; rcases s with _ | _ <;> simp [q, Pool.P0073.qOfT, hps, hp]
  set ν := Pool.P0187.nu P hS hN
  set ωsF := fun ω2 : Pool.P0073.SlotT NE P.D Lt P.K → ι → Bool => Pool.P0073.ωsOfT P.E P.K P.D ω2
  set φF := fun ω2 : Pool.P0073.SlotT NE P.D Lt P.K → ι → Bool => Pool.P0073.φOfT P.K P.D ω2
  set err := (Fintype.card ι : ℝ) * ((T : ℝ) + 1) * Real.exp (-L)
  -- per-array bound
  have hper := fun ω2 => probe_expect_le P ℓ (ωsF ω2) (φF ω2) hS hN rc0 hD hLv hlev hB hLw hqc Λb hΛb hΛ hL T
  -- not-fit indicator dominated by the size indicator
  have hfit : ∀ ω2 (ω : Fin T → RC P),
      (if Fit P ℓ (ωsF ω2) (φF ω2) T (Pool.P0187.ext P rc0 ω) then (0 : ℝ) else 1) ≤
        (if ∀ t < T, (Pool.P0095.members P.D P.Lv (sp P ℓ (Pool.P0187.ext P rc0 ω) (ωsF ω2) (φF ω2) t)).card ≤ m
          then (0 : ℝ) else 1) := by
    intro ω2 ω
    by_cases h : ∀ t < T, (Pool.P0095.members P.D P.Lv (sp P ℓ (Pool.P0187.ext P rc0 ω) (ωsF ω2) (φF ω2) t)).card ≤ m
    · rw [if_pos (fit_of_card P ℓ (ωsF ω2) (φF ω2) m hlay _ T h), if_pos h]
    · rw [if_neg h]; split_ifs <;> norm_num
  have hswap : ∑ ω2, Pool.P0046.bw2 q ω2 * ∑ ω : Fin T → RC P, Pool.P0092.wgt ν ω *
      (if Fit P ℓ (ωsF ω2) (φF ω2) T (Pool.P0187.ext P rc0 ω) then (0 : ℝ) else 1) ≤ δ := by
    calc _ ≤ ∑ ω2, Pool.P0046.bw2 q ω2 * ∑ ω : Fin T → RC P, Pool.P0092.wgt ν ω *
          (if ∀ t < T, (Pool.P0095.members P.D P.Lv (sp P ℓ (Pool.P0187.ext P rc0 ω) (ωsF ω2) (φF ω2) t)).card ≤ m
            then (0 : ℝ) else 1) :=
          Finset.sum_le_sum fun ω2 _ => mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ω _ =>
            mul_le_mul_of_nonneg_left (hfit ω2 ω) (Pool.P0092.wgt_nonneg _ ω)) (bw2_nonneg hq ω2)
      _ = ∑ ω : Fin T → RC P, Pool.P0092.wgt ν ω * ∑ ω2, Pool.P0046.bw2 q ω2 *
          (if ∀ t < T, (Pool.P0095.members P.D P.Lv (sp P ℓ (Pool.P0187.ext P rc0 ω) (ωsF ω2) (φF ω2) t)).card ≤ m
            then (0 : ℝ) else 1) := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun ω _ => Finset.sum_congr rfl fun ω2 _ => by ring
      _ ≤ ∑ ω : Fin T → RC P, Pool.P0092.wgt ν ω * δ :=
          Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hsize _) (Pool.P0092.wgt_nonneg _ ω)
      _ = δ := by rw [← Finset.sum_mul, Pool.P0092.sum_wgt, one_mul]
  have hsum1 : ∑ ω2, Pool.P0046.bw2 q ω2 = 1 := Pool.P0046.sum_bw2 q
  calc _ ≤ ∑ ω2, Pool.P0046.bw2 q ω2 * ((Λb + Wd P L T + P.Bmin) *
          ((univ.filter (fun x => ωsF ω2 x = true ∧ P.E x < T)).card : ℝ)
        + (P.S : ℝ) * T * (err + ∑ ω : Fin T → RC P, Pool.P0092.wgt ν ω *
            if Fit P ℓ (ωsF ω2) (φF ω2) T (Pool.P0187.ext P rc0 ω) then (0 : ℝ) else 1)) :=
        Finset.sum_le_sum fun ω2 _ => mul_le_mul_of_nonneg_left (hper ω2) (bw2_nonneg hq ω2)
    _ = (Λb + Wd P L T + P.Bmin) * ∑ ω2, Pool.P0046.bw2 q ω2 *
          ((univ.filter (fun x => ωsF ω2 x = true ∧ P.E x < T)).card : ℝ)
        + (P.S : ℝ) * T * (err * ∑ ω2, Pool.P0046.bw2 q ω2 + ∑ ω2, Pool.P0046.bw2 q ω2 *
            ∑ ω : Fin T → RC P, Pool.P0092.wgt ν ω *
              if Fit P ℓ (ωsF ω2) (φF ω2) T (Pool.P0187.ext P rc0 ω) then (0 : ℝ) else 1) := by
        simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        · exact Finset.sum_congr rfl fun ω2 _ => by ring
        · congr 1 <;> exact Finset.sum_congr rfl fun ω2 _ => by ring
    _ ≤ _ := by
        rw [expect_sampled P ps p T hT, hsum1, mul_one]
        have hST : (0 : ℝ) ≤ (P.S : ℝ) * T := by positivity
        nlinarith


open Classical in
include hS hN in
/-- **P0187's per-round probing term, averaged over all coins.** `probe_term_eq` (for each array point) composed with
`probe_full`: the array average of `Σ_{t<T} E_t[(1/S)·Σ_y probeVal_t]` is at most `1/S` times `probe_full`'s bound. -/
theorem probe_full_perRound {NE Lt : ℕ} (ps p : ℝ) (hps : 0 ≤ ps ∧ ps ≤ 1) (hp : 0 ≤ p ∧ p ≤ 1) (T : ℕ)
    (hT : T ≤ NE) (m : ℕ) (hlay : ∀ V : Finset ι, V.card ≤ m → Places (P.occ V) V) (δ : ℝ)
    (hsize : ∀ ω : ℕ → RC P, ∑ ω2 : Pool.P0073.SlotT NE P.D Lt P.K → ι → Bool,
        Pool.P0046.bw2 (Pool.P0073.qOfT P.K P.D ps p) ω2 *
          (if ∀ t < T, (Pool.P0095.members P.D P.Lv (sp P ℓ ω (Pool.P0073.ωsOfT P.E P.K P.D ω2)
            (Pool.P0073.φOfT P.K P.D ω2) t)).card ≤ m then (0 : ℝ) else 1) ≤ δ)
    (hD : 0 < P.D) (hLv : 0 < P.Lv) (hlev : ∀ r a, P.lev r a + 1 < P.Lv)
    (hB : 0 < P.Bmin) (hLw : ∀ u x, P.Lw u x = 1) (hqc : Pool.P0189.qB P * P.cB = 1)
    (Λb : ℝ) (hΛb : 0 ≤ Λb) (hΛ : ∀ x c, P.Λ x c ≤ Λb) {L : ℝ} (hL : 0 < L) :
    ∑ ω2 : Pool.P0073.SlotT NE P.D Lt P.K → ι → Bool, Pool.P0046.bw2 (Pool.P0073.qOfT P.K P.D ps p) ω2 *
        ∑ t ∈ range T, Pool.P0129.expect (Pool.P0187.nu P hS hN) t (fun ω' =>
          (1 / (P.S : ℝ)) * ∑ y : Fin P.S, Pool.P0187.probeVal P ℓ (Pool.P0073.ωsOfT P.E P.K P.D ω2)
            (Pool.P0073.φOfT P.K P.D ω2) (Pool.P0187.ext P rc0 ω') t y)
      ≤ (1 / (P.S : ℝ)) * ((Λb + Wd P L T + P.Bmin) * (ps * ((univ.filter (fun x => P.E x < T)).card : ℝ))
        + (P.S : ℝ) * T * ((Fintype.card ι : ℝ) * ((T : ℝ) + 1) * Real.exp (-L) + δ)) := by
  simp only [probe_term_eq P ℓ _ _ hS hN rc0 T]
  have e : ∀ ω2 : Pool.P0073.SlotT NE P.D Lt P.K → ι → Bool,
      Pool.P0046.bw2 (Pool.P0073.qOfT P.K P.D ps p) ω2 * ((1 / (P.S : ℝ)) *
        Pool.P0129.expect (Pool.P0187.nu P hS hN) T (fun ω =>
          ∑ t ∈ range T, ∑ y : Fin P.S, Pool.P0187.probeVal P ℓ (Pool.P0073.ωsOfT P.E P.K P.D ω2)
            (Pool.P0073.φOfT P.K P.D ω2) (Pool.P0187.ext P rc0 ω) t y))
      = (1 / (P.S : ℝ)) * (Pool.P0046.bw2 (Pool.P0073.qOfT P.K P.D ps p) ω2 *
        Pool.P0129.expect (Pool.P0187.nu P hS hN) T (fun ω =>
          ∑ t ∈ range T, ∑ y : Fin P.S, Pool.P0187.probeVal P ℓ (Pool.P0073.ωsOfT P.E P.K P.D ω2)
            (Pool.P0073.φOfT P.K P.D ω2) (Pool.P0187.ext P rc0 ω) t y)) := fun ω2 => by ring
  rw [Finset.sum_congr rfl (fun ω2 _ => e ω2), ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (probe_full P ℓ hS hN rc0 ps p hps hp T hT m hlay δ hsize hD hLv hlev hB hLw hqc
    Λb hΛb hΛ hL) (by positivity)

end Full

open Classical in
/-- **`probe_full`'s size hypothesis from P0156's pool sizes.** For every round-coin path, P0181's pool is P0156's
`zRun` with a fixed slot sequence and a fixed retirement rule, so `prob_members_large_Z` bounds the probability (over
the coin array) that some start-pool member set before `T ≤ NE` exceeds `m`, whenever `m` is at least P0109's bound
`D·((s0 + D·Lv·S') + (Lv−1)·S') + D·s0`. -/
theorem hsize_of_sizes {NE Lt : ℕ} (ps p : ℝ) (hps : 0 ≤ ps ∧ ps ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hLw : ∀ u x, P.Lw u x = 1) (hE : Monotone P.E) (hBt : Pool.P0065.BtHyp P.D P.Bt) (hLv : 0 < P.Lv)
    (hlev : ∀ r a, P.lev r a + 1 < P.Lv) (hs1 : 1 ≤ P.S) (hR : 1 ≤ P.R)
    (hT' : (P.S : ℝ) * NE ≤ 2 ^ (P.R - 1) * P.θ) (M0 : ℝ) (kk : ℕ) (hM0 : 16 * P.R ≤ M0)
    (hk : 4 * P.R * kk ≤ M0) (hp : p * (Real.exp 1 - 1) ≤ 1 / (32 * P.R))
    (hlevLt : ∀ a < NE, ∀ r < P.D, P.lev r a ≤ Lt) (s0 : ℕ) (δs : ℝ)
    (hs : ∀ a r : ℕ, a < NE → r < P.D →
      ∑ F ∈ (Finset.univ.filter fun c => P.E c = a ∧ P.thr0 c = r).powerset,
        ps ^ F.card * (1 - ps) ^ ((Finset.univ.filter fun c => P.E c = a ∧ P.thr0 c = r).card - F.card) *
          (if s0 < F.card then 1 else 0) ≤ δs)
    (S' : ℝ) (hM0S : M0 ≤ S') (hS0 : 0 ≤ S')
    (hρS : (1 - 1 / (4 * P.R : ℝ)) ^ P.K * (S' + (s0 + P.D * P.Lv * S')) ≤ S')
    (m : ℕ) (hm : (P.D : ℝ) * ((s0 + P.D * P.Lv * S') + (P.Lv - 1 : ℕ) * S') + P.D * s0 ≤ m)
    (T : ℕ) (hT : T ≤ NE) (ω : ℕ → RC P) :
    ∑ ω2 : Pool.P0073.SlotT NE P.D Lt P.K → ι → Bool, Pool.P0046.bw2 (Pool.P0073.qOfT P.K P.D ps p) ω2 *
        (if ∀ t < T, (Pool.P0095.members P.D P.Lv (sp P ℓ ω (Pool.P0073.ωsOfT P.E P.K P.D ω2)
          (Pool.P0073.φOfT P.K P.D ω2) t)).card ≤ m then (0 : ℝ) else 1)
      ≤ NE * P.D * δs + NE * P.D * (Lt + 1) * P.K * Pool.P0042.delta (Fintype.card ι) p P.R kk M0 := by
  have hL0 : ∀ u x, 0 ≤ Lz P ℓ u x := fun u x => by unfold Lz; rw [hLw, one_mul]; exact Nat.cast_nonneg _
  have hL1 : ∀ u x, Lz P ℓ u x ≤ 1 := fun u x => by
    unfold Lz; rw [hLw, one_mul]; cases ℓ u (P.arm x) <;> simp
  have h := Pool.P0156.prob_members_large_Z P.E P.thr0 P.θ P.R P.K P.D P.Lv P.Bt P.lev P.S (Lz P ℓ) P.occ
    (fun v => (ω v).1) (rhZ P ℓ ω) (NE := NE) (Lt := Lt) M0 kk hps hp0 hp1 hE hBt hLv hlev hs1 hL0 hL1 hR hT' hM0 hk hp
    hlevLt s0 δs hs S' hM0S hS0 hρS
  refine le_trans (Finset.sum_le_sum fun ω2 _ => mul_le_mul_of_nonneg_left ?_ ?_) h
  · by_cases hc : ∀ a < NE, ((Pool.P0095.members P.D P.Lv (Pool.P0065.startPools P.E P.thr0 P.D P.Lv P.Bt
        (Pool.P0073.ωsOfT P.E P.K P.D ω2) a (Pool.P0156.zRun P.E P.thr0 P.θ P.R P.K P.D P.Lv P.Bt P.lev P.S
          (Lz P ℓ) P.occ (fun v => (ω v).1) (rhZ P ℓ ω) (Pool.P0073.ωsOfT P.E P.K P.D ω2)
          (Pool.P0073.φOfT P.K P.D ω2) a).pools)).card : ℝ) ≤
        P.D * ((s0 + P.D * P.Lv * S') + (P.Lv - 1 : ℕ) * S') + P.D * s0
    · have hfit : ∀ t < T, (Pool.P0095.members P.D P.Lv (sp P ℓ ω (Pool.P0073.ωsOfT P.E P.K P.D ω2)
          (Pool.P0073.φOfT P.K P.D ω2) t)).card ≤ m := by
        intro t ht
        have := hc t (by omega)
        exact_mod_cast this.trans hm
      rw [if_pos hfit, if_pos hc]
    · rw [if_neg hc]; split_ifs <;> norm_num
  · exact bw2_nonneg (fun s c => by rcases s with _ | _ <;> simp [Pool.P0073.qOfT, hps, hp0, hp1]) ω2

end Pool.P0213
