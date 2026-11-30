import Pool.P0116.Law

/-!
# Regret of the threaded K-query machine (general parameters)

* `mem_startPools_cases`, **`card_SPA_le`**: on a P0073-good run, every start pool before `NE` has at most
  `D·Lv·(s0 + D·Lv·S) + D·s0` copies.
* `bad_le_notGood`, **`prob_bad_le`**: the probability of a bad array is at most P0073's bad-run probability
  `NE·D·δs + NE·D·(Lf+1)·K·delta` when `Ns ≥ D·Lv·(s0 + D·Lv·S) + D·s0`.
* `palgLoss_le_one`, `Aid_le_one`, **`hA_Aid`**: the ideal learner satisfies P0086/P0091's interval hypothesis with
  `α = (2L+1)(log |Spec| + δ·NE)/η`, `β = η/2` (P0089's `hedge_interval_hyp`, `|ρM| ≤ δ/2` by P0096).
* **`regret_le`**: P0064 regret of P0104's machine over days `0..NE` on every loss sequence, combining
  `sum_expLoss_le`, P0091's `expected_regretT`, `prob_bad_le` and `bestLoss`.
-/

open Finset Pool.P0001 Pool.P0015 Pool.P0030 Pool.P0042 Pool.P0052 Pool.P0065 Pool.P0104 Pool.P0113

namespace Pool.P0116


variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι] {p : Prm n ι} {NE : ℕ}

section Size

omit [Fintype ι] [DecidableEq ι] in
/-- A copy of a start pool was in the boundary pools or was just sampled by a thread with a new epoch. -/
theorem mem_startPools_cases [Fintype ι] {E thr0 : ι → ℕ} {D Lv : ℕ} {Bt : ℕ → ℕ} {ωs : ι → Bool} {a : ℕ}
    {P : ℕ → ℕ → Finset ι} {r ℓ : ℕ} {c : ι} (hc : c ∈ startPools E thr0 D Lv Bt ωs a P r ℓ) :
    (∃ r' ℓ', c ∈ P r' ℓ') ∨ (r < D ∧ Bt r ∣ a ∧ c ∈ newAtT E thr0 ωs a r) := by
  unfold startPools sample at hc
  have hinh : ∀ r ℓ, c ∈ inherit D Lv Bt a P r ℓ → ∃ r' ℓ', c ∈ P r' ℓ' := by
    intro r ℓ h'
    unfold inherit at h'
    split_ifs at h' with h1 h2 h3
    · exact ⟨r, ℓ, h'⟩
    · rcases Finset.mem_union.1 h' with h' | h'
      · exact ⟨r, 0, h'⟩
      · simp only [Finset.mem_biUnion] at h'
        obtain ⟨r', -, ℓ', -, h'⟩ := h'
        exact ⟨r', ℓ', h'⟩
    · exact ⟨r, ℓ, h'⟩
    · simp at h'
  split_ifs at hc with hs
  · rcases Finset.mem_union.1 hc with hc | hc
    · exact Or.inl (hinh r 0 hc)
    · exact Or.inr ⟨hs.2.2, hs.2.1, hc⟩
  · exact Or.inl (hinh r ℓ hc)

open Classical in
/-- **Start-pool size on a good run** (P0073's `GoodRunT`): every start pool before `NE` has at most
`D·Lv·(s0 + D·Lv·S) + D·s0` copies. -/
theorem card_SPA_le (h : Hyp p NE) (hB : BtHyp p.D p.Bt) (ℓs : LossSeq n) (ω' : Arr p NE → Bool)
    {s0 S : ℕ} {M0 ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hgood : Pool.P0073.GoodRunT p.E p.thr0 (Pool.P0061.cumL (cuT p ℓs)) p.θ p.R p.K p.D p.Lv p.Bt p.lev
      (Pool.P0082.ωsC p.E NE p.D p.Lf p.K ω') (Pool.P0082.φC NE p.D p.Lf p.K ω') NE s0 M0 ρ)
    (hM0 : M0 ≤ S) (hρS : ρ * (S + (s0 + p.D * p.Lv * S)) ≤ S) {a : ℕ} (ha : a < NE) :
    (Finset.univ.biUnion (mkP p (SPA p NE ℓs ω' a))).card ≤ p.D * p.Lv * (s0 + p.D * p.Lv * S) + p.D * s0 := by
  set ωs := Pool.P0082.ωsC p.E NE p.D p.Lf p.K ω'
  set φ := Pool.P0082.φC NE p.D p.Lf p.K ω'
  set TPa := tpools p.E p.thr0 (Pool.P0061.cumL (cuT p ℓs)) p.θ p.R p.K p.D p.Lv p.Bt p.lev ωs φ a
  have hsz := Pool.P0073.tpools_card_le hB h.hLv h.hlev ωs φ NE s0 M0 ρ S hρ0 hgood hM0 (Nat.cast_nonneg S)
    hρS a ha.le
  have hok := tpools_ok (C := Pool.P0061.cumL (cuT p ℓs)) (θ := p.θ) (R := p.R) (K := p.K) (lev := p.lev)
    (E := p.E) (thr0 := p.thr0) (Bt := p.Bt) h.hD h.hLv h.hlev ωs φ a
  set X := (range p.D).biUnion (fun r => (range p.Lv).biUnion (TPa r))
  set Y := (range p.D).biUnion (fun r => if p.Bt r ∣ a then newAtT p.E p.thr0 ωs a r else ∅)
  have hsub : Finset.univ.biUnion (mkP p (SPA p NE ℓs ω' a)) ⊆ X ∪ Y := by
    intro c hc
    rw [mem_U_mkP p h.hD h.hLv (by
      intro r ℓ hr
      ext d; simp only [Finset.notMem_empty, iff_false]
      intro hd
      have := (start_ok h.hD h.hLv hok ωs) d r ℓ hd
      omega)] at hc
    obtain ⟨r, ℓ, hc⟩ := hc
    rcases mem_startPools_cases hc with ⟨r', ℓ', hc'⟩ | ⟨hr, hdv, hc'⟩
    · have := hok c r' ℓ' hc'
      refine Finset.mem_union_left _ ?_
      simp only [X, Finset.mem_biUnion, Finset.mem_range]
      exact ⟨r', this.2.2.2, ℓ', this.2.2.1, hc'⟩
    · refine Finset.mem_union_right _ ?_
      simp only [Y, Finset.mem_biUnion, Finset.mem_range]
      exact ⟨r, hr, by rw [if_pos hdv]; exact hc'⟩
  have hX : X.card ≤ p.D * p.Lv * (s0 + p.D * p.Lv * S) := by
    refine (Finset.card_biUnion_le).trans ?_
    calc ∑ r ∈ range p.D, ((range p.Lv).biUnion (TPa r)).card
        ≤ ∑ _r ∈ range p.D, p.Lv * (s0 + p.D * p.Lv * S) := by
          refine Finset.sum_le_sum fun r _ => (Finset.card_biUnion_le).trans ?_
          calc ∑ ℓ ∈ range p.Lv, (TPa r ℓ).card ≤ ∑ _ℓ ∈ range p.Lv, (s0 + p.D * p.Lv * S) := by
                refine Finset.sum_le_sum fun ℓ _ => ?_
                rcases Nat.eq_zero_or_pos ℓ with hl | hl
                · subst hl
                  have := hsz.2.1 r
                  exact_mod_cast this
                · have h1 := hsz.1 r ℓ (by omega)
                  have h2 : (TPa r ℓ).card ≤ S := by exact_mod_cast h1
                  have : S ≤ p.D * p.Lv * S := Nat.le_mul_of_pos_left _ (Nat.mul_pos h.hD h.hLv)
                  omega
            _ = p.Lv * (s0 + p.D * p.Lv * S) := by simp
      _ = p.D * p.Lv * (s0 + p.D * p.Lv * S) := by simp; ring
  have hY : Y.card ≤ p.D * s0 := by
    refine (Finset.card_biUnion_le).trans ?_
    calc ∑ r ∈ range p.D, (if p.Bt r ∣ a then newAtT p.E p.thr0 ωs a r else ∅).card
        ≤ ∑ _r ∈ range p.D, s0 := by
          refine Finset.sum_le_sum fun r hr => ?_
          split_ifs with hdv
          · exact hgood.1 a ha r (Finset.mem_range.1 hr) hdv
          · simp
      _ = p.D * s0 := by simp
  calc _ ≤ (X ∪ Y).card := Finset.card_le_card hsub
    _ ≤ X.card + Y.card := Finset.card_union_le _ _
    _ ≤ _ := by omega

end Size

section Prob

attribute [local instance] Pool.P0082.coinFintype

open Classical in
/-- Pointwise comparison with P0073's good-run event, after reindexing the array as P0073's curried array. -/
theorem bad_le_notGood (h : Hyp p NE) (hB : BtHyp p.D p.Bt) (ℓs : LossSeq n) {ps q : ℝ}
    (hps : 0 ≤ ps ∧ ps ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hR : 1 ≤ p.R) (M0 : ℝ) (s0 S : ℕ) (hM0S : M0 ≤ S)
    (hρS : (1 - 1 / (4 * p.R : ℝ)) ^ p.K * (S + (s0 + p.D * p.Lv * S)) ≤ S)
    (hNs : p.D * p.Lv * (s0 + p.D * p.Lv * S) + p.D * s0 ≤ p.Ns) :
    ∑ ω' : Arr p NE → Bool, Pool.P0048.wtv (Pool.P0091.pC ps q) ω' * (if BadA p NE ℓs ω' then 1 else 0) ≤
      ∑ ω2 : Pool.P0073.SlotT NE p.D p.Lf p.K → ι → Bool, Pool.P0046.bw2 (Pool.P0073.qOfT p.K p.D ps q) ω2 *
        (if Pool.P0073.GoodRunT p.E p.thr0 (Pool.P0061.cumL (cuT p ℓs)) p.θ p.R p.K p.D p.Lv p.Bt p.lev
            (Pool.P0073.ωsOfT p.E p.K p.D ω2) (Pool.P0073.φOfT p.K p.D ω2) NE s0 M0
            ((1 - 1 / (4 * p.R : ℝ)) ^ p.K) then 0 else 1) := by
  have hR' : (1 : ℝ) ≤ p.R := by exact_mod_cast hR
  have hρ0 : 0 ≤ (1 - 1 / (4 * p.R : ℝ)) ^ p.K := by
    apply pow_nonneg
    rw [sub_nonneg, div_le_one (by linarith)]
    linarith
  rw [← (Equiv.curry (Pool.P0073.SlotT NE p.D p.Lf p.K) ι Bool).symm.sum_comp]
  refine Finset.sum_le_sum fun ω2 _ => ?_
  simp only [Equiv.curry_symm_apply]
  have hw : Pool.P0048.wtv (Pool.P0091.pC ps q) (Function.uncurry ω2) =
      Pool.P0046.bw2 (Pool.P0073.qOfT p.K p.D ps q) ω2 := Pool.P0091.wtv_uncurryT ω2
  rw [hw]
  have hw0 : 0 ≤ Pool.P0046.bw2 (Pool.P0073.qOfT p.K p.D ps q) ω2 :=
    Finset.prod_nonneg fun s _ => Finset.prod_nonneg fun c _ => by
      cases s <;> split_ifs <;> simp [Pool.P0073.qOfT] <;> linarith [hps.1, hps.2]
  refine mul_le_mul_of_nonneg_left ?_ hw0
  by_cases hg : Pool.P0073.GoodRunT p.E p.thr0 (Pool.P0061.cumL (cuT p ℓs)) p.θ p.R p.K p.D p.Lv p.Bt p.lev
      (Pool.P0073.ωsOfT p.E p.K p.D ω2) (Pool.P0073.φOfT p.K p.D ω2) NE s0 M0 ((1 - 1 / (4 * p.R : ℝ)) ^ p.K)
  · rw [if_pos hg, if_neg]
    rintro ⟨a, ha, hlt⟩
    have := card_SPA_le h hB ℓs (Function.uncurry ω2) hρ0 hg hM0S hρS ha
    omega
  · rw [if_neg hg]
    split_ifs <;> norm_num

/-- **Probability of a bad array** (some start pool exceeds the capacity): at most P0073's bad-run
probability `NE·D·δs + NE·D·(Lf+1)·K·delta`, when `Ns ≥ D·Lv·(s0 + D·Lv·S) + D·s0`. -/
theorem prob_bad_le (h : Hyp p NE) (hB : BtHyp p.D p.Bt) (ℓs : LossSeq n) {ps q : ℝ}
    (hps : 0 ≤ ps ∧ ps ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hEm : Monotone p.E) (Tmax : ℝ)
    (hC : ∀ i a b, a ≤ b → b ≤ NE → 0 ≤ Lint (Pool.P0061.cumL (cuT p ℓs)) i a b ∧
      Lint (Pool.P0061.cumL (cuT p ℓs)) i a b ≤ Tmax)
    (hR : 1 ≤ p.R) (hTm : Tmax ≤ 2 ^ (p.R - 1) * p.θ) (M0 : ℝ) (kk : ℕ) (hM0 : 16 * p.R ≤ M0)
    (hk : 4 * p.R * kk ≤ M0) (hq : q * (Real.exp 1 - 1) ≤ 1 / (32 * p.R))
    (hlevLt : ∀ a < NE, ∀ r < p.D, p.lev r a ≤ p.Lf) (s0 : ℕ) (δs : ℝ)
    (hs : ∀ a r : ℕ, a < NE → r < p.D →
      ∑ F ∈ (Finset.univ.filter fun c => p.E c = a ∧ p.thr0 c = r).powerset,
        ps ^ F.card * (1 - ps) ^ ((Finset.univ.filter fun c => p.E c = a ∧ p.thr0 c = r).card - F.card) *
          (if s0 < F.card then 1 else 0) ≤ δs)
    (S : ℕ) (hM0S : M0 ≤ S) (hρS : (1 - 1 / (4 * p.R : ℝ)) ^ p.K * (S + (s0 + p.D * p.Lv * S)) ≤ S)
    (hNs : p.D * p.Lv * (s0 + p.D * p.Lv * S) + p.D * s0 ≤ p.Ns) :
    ∑ ω' : Arr p NE → Bool, Pool.P0048.wtv (Pool.P0091.pC ps q) ω' *
        (@ite ℝ (BadA p NE ℓs ω') (Classical.propDecidable _) 1 0) ≤
      NE * p.D * δs + NE * p.D * (p.Lf + 1) * p.K * Pool.P0042.delta (Fintype.card ι) q p.R kk M0 := by
  have hb := bad_le_notGood h hB ℓs hps hq0 hq1 hR M0 s0 S hM0S hρS hNs
  have hP := Pool.P0073.prob_not_goodRunT p.E p.thr0 (Pool.P0061.cumL (cuT p ℓs)) p.θ p.R p.K p.D p.Lv p.Bt
      p.lev M0 kk (NE := NE) (Lt := p.Lf) hps hq0 hq1 hEm h.hD h.hLv h.hlev Tmax hC hR hTm hM0 hk hq hlevLt s0 δs
      hs
  refine hb.trans ?_
  convert hP using 2
  ext x; simp

end Prob

section Final

omit [DecidableEq ι] [LinearOrder ι] in
/-- P0089's played loss is at most `1` for losses in `[0, 1]`. -/
theorem palgLoss_le_one {ι' : Type*} [Fintype ι'] {q' : ι' → ℝ} (hq' : ∀ i, 0 < q' i) {η : ℝ}
    {aw : ℕ → ι' → Bool} {c : ℕ → ι' → ℝ} {ρ : ℕ → ℝ} (hc0 : ∀ t i, 0 ≤ c t i) (hc1 : ∀ t i, c t i ≤ 1)
    (t : ℕ) : Pool.P0089.palgLoss q' η aw c ρ t ≤ 1 := by
  unfold Pool.P0089.palgLoss
  by_cases hex : ∃ i, aw t i = true
  · obtain ⟨i, hi⟩ := hex
    calc ∑ j, Pool.P0089.pprob q' η aw c ρ t j * c t j ≤ ∑ j, Pool.P0089.pprob q' η aw c ρ t j :=
          Finset.sum_le_sum fun j _ => by
            have := Pool.P0089.pprob_nonneg (η := η) (aw := aw) (c := c) (ρ := ρ) hq' t j
            nlinarith [hc1 t j]
      _ = 1 := Pool.P0089.sum_pprob hq' t hi
  · push Not at hex
    have : ∀ j, Pool.P0089.pprob q' η aw c ρ t j = 0 := fun j => by
      simp [Pool.P0089.pprob, hex j]
    simp [this]

theorem Aid_le_one [NeZero n] (ℓs : LossSeq n) (ω' : Arr p NE → Bool) (a : ℕ) : Aid p NE ℓs ω' a ≤ 1 := by
  unfold Aid
  split_ifs
  · exact palgLoss_le_one (fun _ => one_pos) (fun t i => Nat.cast_nonneg _)
      (fun t i => by
        show ((lvU p ℓs t i.1 : ℕ) : ℝ) ≤ 1
        exact_mod_cast lvU_le t i.1) a
  · cases ℓs (a + 1) ⟨0, NeZero.pos n⟩ <;> simp
  · exact zero_le_one

/-- **The ideal learner satisfies P0086/P0091's interval hypothesis** (P0089's `hedge_interval_hyp` with
`|ρM| ≤ δ/2`): within `α + β·len` of every copy present on an interval, `α = (2L+1)(log |Spec| + δ·NE)/η`,
`β = η/2`. -/
theorem hA_Aid [NeZero n] [Nonempty ι] (h : Hyp p NE) (ℓs : LossSeq n) (ω' : Arr p NE → Bool) (hη : 0 < p.η)
    (f : ι) (s s' : ℕ) (hss' : s ≤ s') (hpres : ∀ u, s ≤ u → u < s' → presentA p NE ℓs ω' u f) :
    ∑ u ∈ Finset.Ico s s', Aid p NE ℓs ω' u ≤ ∑ u ∈ Finset.Ico s s', cuT p ℓs u f +
      (2 * p.L + 1) * (Real.log (Fintype.card (Pool.P0089.Spec ι p.L)) + 2 * (p.δ / 2) * NE) / p.η +
        p.η / 2 * ((s' - s : ℕ) : ℝ) := by
  have hc0 : ∀ t f, 0 ≤ cuT p ℓs t f := fun _ _ => Nat.cast_nonneg _
  have hc1 : ∀ t f, cuT p ℓs t f ≤ 1 := fun t f => by
    show ((lvU p ℓs t f : ℕ) : ℝ) ≤ 1; exact_mod_cast lvU_le t f
  have hP := Pool.P0089.hedge_interval_hyp (L := p.L) (presentA p NE ℓs ω') (cuT p ℓs) hc0 hc1 hη
    (δ := p.δ / 2) (by have := h.hδ; positivity)
    (Pool.P0096.ρM (fun _ => (1 : ℝ)) p.η p.δ (Pool.P0089.specAw (L := p.L) (presentA p NE ℓs ω')) (bT p ℓs))
    (fun t => Pool.P0096.abs_ρM_le h.hδ t) NE h.hL f s s' hss' hpres
  simp only at hP
  refine le_of_eq_of_le (Finset.sum_congr rfl fun u hu => ?_) hP
  rw [Finset.mem_Ico] at hu
  unfold Aid
  have hex : ∃ f, presentA p NE ℓs ω' u f := ⟨f, hpres u hu.1 hu.2⟩
  split_ifs <;> first | rfl | (exfalso; tauto)

attribute [local instance] Pool.P0082.coinFintype in
open Classical in
/-- **Regret of the threaded K-query machine** (general parameters). For every loss sequence, over days
`0, …, NE`:
`regret ≤ 1 + (θ+Rα)·NE/B₀ + β·NE + ((θ+Rα)ρ + 1)·(D·Lv·(s0+D·Lv·S+1)/(ps(1−q)^{K·D(2L'+NE/2^{L'}+1)}) + D·NE·Pb)
  + NE·Pb`, with `α = (2L+1)(log |Spec| + δ·NE)/η`, `β = η/2`, `Pb = NE·D·δs + NE·D·(Lf+1)·K·delta`. -/
theorem regret_le [NeZero n] [Nonempty ι] (h : Hyp p NE) (hEN : ∀ c, p.E c < NE) (hB : BtHyp p.D p.Bt)
    {Lsch : ℕ} (hlevT : p.lev = Pool.P0085.levTh Lsch p.Bt) (hLv2 : Lsch + 2 ≤ p.Lv) (hLt : Lsch ≤ p.Lf)
    (hT : p.Bt 0 ∣ NE) (cstar : Fin n → ℕ → ℕ → ι)
    (hE : ∀ i j a, j ≤ p.D - 1 → p.Bt j ∣ a → a < NE → p.E (cstar i j a) = a)
    (hthr : ∀ i j a, j ≤ p.D - 1 → p.Bt j ∣ a → a < NE → p.thr0 (cstar i j a) = j)
    (harm : ∀ i j a, j ≤ p.D - 1 → p.Bt j ∣ a → a < NE → p.arm (cstar i j a) = i)
    (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ : ∀ j, j + 1 < p.D → (p.Bt j : ℝ) ≤ ρ * p.Bt (j + 1))
    {ps q : ℝ} (hps0 : 0 < ps) (hps1 : ps ≤ 1) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hEm : Monotone p.E) (hθ : 0 ≤ p.θ) (hR1 : 1 ≤ p.R) (hη : 0 < p.η)
    (hTm : (NE : ℝ) ≤ 2 ^ (p.R - 1) * p.θ) (M0 : ℝ) (kk : ℕ) (hM0 : 16 * p.R ≤ M0)
    (hk : 4 * p.R * kk ≤ M0) (hq : q * (Real.exp 1 - 1) ≤ 1 / (32 * p.R)) (s0 : ℕ) (δs : ℝ)
    (hs : ∀ a r : ℕ, a < NE → r < p.D →
      ∑ F ∈ (Finset.univ.filter fun c => p.E c = a ∧ p.thr0 c = r).powerset,
        ps ^ F.card * (1 - ps) ^ ((Finset.univ.filter fun c => p.E c = a ∧ p.thr0 c = r).card - F.card) *
          (if s0 < F.card then 1 else 0) ≤ δs)
    (S : ℕ) (hM0S : M0 ≤ S) (hρS : (1 - 1 / (4 * p.R : ℝ)) ^ p.K * (S + (s0 + p.D * p.Lv * S)) ≤ S)
    (hNs : p.D * p.Lv * (s0 + p.D * p.Lv * S) + p.D * s0 ≤ p.Ns) (ℓs : LossSeq n) :
    (mach p ⟨hps0.le, hps1⟩ ⟨hq0, hq1.le⟩).toQ.regret ℓs (NE + 1) ≤
      1 + ((p.θ + p.R * ((2 * p.L + 1) * (Real.log (Fintype.card (Pool.P0089.Spec ι p.L)) +
          2 * (p.δ / 2) * NE) / p.η)) * (NE / p.Bt 0) + p.η / 2 * NE +
        ((p.θ + p.R * ((2 * p.L + 1) * (Real.log (Fintype.card (Pool.P0089.Spec ι p.L)) +
          2 * (p.δ / 2) * NE) / p.η)) * ρ + 1) *
          ((p.D * p.Lv * (s0 + p.D * p.Lv * S + 1) : ℝ) /
              (ps * (1 - q) ^ (p.K * (p.D * (2 * Lsch + NE / 2 ^ Lsch + 1)))) +
            p.D * NE * (NE * p.D * δs + NE * p.D * (p.Lf + 1) * p.K *
              Pool.P0042.delta (Fintype.card ι) q p.R kk M0))) +
      NE * (NE * p.D * δs + NE * p.D * (p.Lf + 1) * p.K * Pool.P0042.delta (Fintype.card ι) q p.R kk M0) := by
  set α := (2 * p.L + 1) * (Real.log (Fintype.card (Pool.P0089.Spec ι p.L)) + 2 * (p.δ / 2) * NE) / p.η
    with hαdef
  set Pb := NE * p.D * δs + NE * p.D * (p.Lf + 1) * p.K * Pool.P0042.delta (Fintype.card ι) q p.R kk M0
    with hPb
  have hps : 0 ≤ ps ∧ ps ≤ 1 := ⟨hps0.le, hps1⟩
  have hqq : 0 ≤ q ∧ q ≤ 1 := ⟨hq0, hq1.le⟩
  -- the comparator
  obtain ⟨istar, hbest⟩ := exists_bestLoss_eq ℓs (NE + 1)
  set g : ℕ → ℝ := fun u => ((ℓs (u + 1) istar).toNat : ℝ) with hgdef
  have hbest' : ∑ u ∈ range NE, g u ≤ bestLoss ℓs (NE + 1) := by
    rw [hbest, cumLoss, Finset.sum_range_succ']
    have : (0 : ℝ) ≤ ((ℓs 0 istar).toNat : ℝ) := Nat.cast_nonneg _
    simp only [hgdef]
    linarith
  -- the machine's expected loss
  have hexp := sum_expLoss_le h hEN hps hqq ℓs
  -- the coin-law total mass
  have hw1 : ∑ ω' : Arr p NE → Bool, Pool.P0048.wtv (Pool.P0091.pC ps q) ω' = 1 := Pool.P0048.sum_wtv _
  have hw0 : ∀ ω' : Arr p NE → Bool, 0 ≤ Pool.P0048.wtv (Pool.P0091.pC ps q) ω' := by
    intro ω'
    refine Pool.P0048.wtv_nonneg (fun x => ?_) (fun x => ?_) ω' <;>
      rcases x with ⟨s | s, c⟩ <;> simp [Pool.P0091.pC, Pool.P0073.qOfT] <;> linarith
  -- P0091 on the ideal learner
  have hlev' : ∀ r a, Pool.P0085.levTh Lsch p.Bt r a + 1 < p.Lv := fun r a => by
    rw [← hlevT]; exact h.hlev r a
  have hP91 := Pool.P0091.expected_regretT (ι := ι) (E := p.E) (thr0 := p.thr0) (θ := p.θ) (R := p.R)
    (K := p.K) (D := p.D) (Lv := p.Lv) (Bt := p.Bt) (NE := NE) (Lt := p.Lf) (L := Lsch) hB hLv2 hLt hT
    (cuT p ℓs) (cstar istar)
    (fun j a hj hd ha => hE istar j a hj hd ha) (fun j a hj hd ha => hthr istar j a hj hd ha) g
    (fun j a u hj hd ha => by
      show ((lvU p ℓs u (cstar istar j a) : ℕ) : ℝ) = _
      simp only [lvU, harm istar j a hj hd ha, hgdef])
    (Aid p NE ℓs) α (p.η / 2) 1
    (by rw [hαdef]; have : (1 : ℝ) ≤ Fintype.card (Pool.P0089.Spec ι p.L) := by
          exact_mod_cast Fintype.card_pos
        have := Real.log_nonneg this; have := h.hδ; positivity)
    (by positivity) hθ hR1 zero_le_one
    (fun ω f s s' hss' hpres => by
      have := hA_Aid h ℓs ω hη f s s' hss' (fun u h1 h2 => by
        obtain ⟨r, ℓ, hm⟩ := hpres u h1 h2
        refine ⟨r, ℓ, ?_⟩
        unfold SPA; rw [hlevT]; exact hm)
      simpa [hαdef] using this)
    (fun ω u => by
      have h1 := Aid_le_one ℓs ω u
      have h2 : 0 ≤ g u := Nat.cast_nonneg _
      linarith)
    ρ hρ0 hρ hps0 hps1 hq0 hq1 hEm NE
    (fun i a b hab hb => by
      rw [Pool.P0061.Lint_cumL _ i hab]
      refine ⟨Finset.sum_nonneg fun u _ => Nat.cast_nonneg _, ?_⟩
      calc ∑ u ∈ Ico a b, cuT p ℓs u i ≤ ∑ _u ∈ Ico a b, (1 : ℝ) := Finset.sum_le_sum fun u _ => by
            show ((lvU p ℓs u i : ℕ) : ℝ) ≤ 1; exact_mod_cast lvU_le u i
        _ = (b - a : ℕ) := by simp
        _ ≤ NE := by exact_mod_cast (show b - a ≤ NE by omega))
    hTm M0 kk hM0 hk hq s0 δs hs S hM0S hρS
  -- the bad-array probability
  have hlevLt : ∀ a < NE, ∀ r < p.D, p.lev r a ≤ p.Lf := fun a _ r _ => by
    rw [hlevT]; have := Pool.P0062.levPR_le Lsch ((a + 1) / p.Bt r - 1)
    unfold Pool.P0085.levTh; omega
  have hbad := prob_bad_le h hB ℓs hps hq0 hq1.le hEm NE
    (fun i a b hab hb => by
      rw [Pool.P0061.Lint_cumL _ i hab]
      refine ⟨Finset.sum_nonneg fun u _ => Nat.cast_nonneg _, ?_⟩
      calc ∑ u ∈ Ico a b, cuT p ℓs u i ≤ ∑ _u ∈ Ico a b, (1 : ℝ) := Finset.sum_le_sum fun u _ => by
            show ((lvU p ℓs u i : ℕ) : ℝ) ≤ 1; exact_mod_cast lvU_le u i
        _ = (b - a : ℕ) := by simp
        _ ≤ NE := by exact_mod_cast (show b - a ≤ NE by omega))
    hR1 hTm M0 kk hM0 hk hq hlevLt s0 δs hs S hM0S hρS hNs
  -- combine
  have hP91' : ∑ ω' : Arr p NE → Bool, Pool.P0048.wtv (Pool.P0091.pC ps q) ω' *
      ∑ u ∈ range NE, (Aid p NE ℓs ω' u - g u) ≤
      (p.θ + p.R * α) * (NE / p.Bt 0) + p.η / 2 * NE + ((p.θ + p.R * α) * ρ + 1) *
        ((p.D * p.Lv * (s0 + p.D * p.Lv * S + 1) : ℝ) /
            (ps * (1 - q) ^ (p.K * (p.D * (2 * Lsch + NE / 2 ^ Lsch + 1)))) + p.D * NE * Pb) := by
    convert hP91 using 2
    ext x; simp
  have hsplit : ∑ ω' : Arr p NE → Bool, Pool.P0048.wtv (Pool.P0091.pC ps q) ω' *
      (∑ a ∈ range NE, Aid p NE ℓs ω' a + NE * (if BadA p NE ℓs ω' then 1 else 0)) =
      ∑ ω' : Arr p NE → Bool, Pool.P0048.wtv (Pool.P0091.pC ps q) ω' *
        ∑ u ∈ range NE, (Aid p NE ℓs ω' u - g u) + ∑ u ∈ range NE, g u +
      NE * ∑ ω' : Arr p NE → Bool, Pool.P0048.wtv (Pool.P0091.pC ps q) ω' *
        (if BadA p NE ℓs ω' then 1 else 0) := by
    have e1 : ∀ ω' : Arr p NE → Bool, Pool.P0048.wtv (Pool.P0091.pC ps q) ω' *
        (∑ a ∈ range NE, Aid p NE ℓs ω' a + NE * (if BadA p NE ℓs ω' then 1 else 0)) =
        Pool.P0048.wtv (Pool.P0091.pC ps q) ω' * ∑ u ∈ range NE, (Aid p NE ℓs ω' u - g u) +
        Pool.P0048.wtv (Pool.P0091.pC ps q) ω' * ∑ u ∈ range NE, g u +
        NE * (Pool.P0048.wtv (Pool.P0091.pC ps q) ω' * (if BadA p NE ℓs ω' then 1 else 0)) := by
      intro ω'
      rw [Finset.sum_sub_distrib]; ring
    rw [Finset.sum_congr rfl fun ω' _ => e1 ω', Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, hw1, one_mul, ← Finset.mul_sum]
  unfold Pool.P0015.QMachine.regret
  rw [hsplit] at hexp
  have hNE0 : (0 : ℝ) ≤ NE := Nat.cast_nonneg _
  have := mul_le_mul_of_nonneg_left hbad hNE0
  linarith

end Final

end Pool.P0116
