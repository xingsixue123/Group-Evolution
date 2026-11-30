import Pool.P0085.Count
import Pool.P0082.Count
import Pool.P0086.Asm

open Finset Pool.P0065 Pool.P0048 Pool.P0082

/-!
# Expected regret of the threaded K-query Peng–Rubinstein baseline (assembly of P0086, P0082, P0085)

* `pC`: coin probabilities on P0082's array (`ps` on sampling slots, `q` on filter slots).
* `piS_oppSet_ge`: under the per-thread schedule `levTh` of P0085, a copy's opportunity (P0082's `oppSet`) has
  probability at least `ps·(1 − q)^{K·D·(2L + NE/2^L + 1)}` (P0085's slot count).
* `sum_nBad_le`: the walk's bad points (P0057's `nBad` of P0086's `evW`), summed over threads, are P0082's bad
  opportunities.
* `expected_bound`: `E[Σ_{u<NE} (A − g)] ≤ (θ+Rα)·NE/Bt 0 + β·NE + (2(θ+Rα) + Bep)·(D·Lv·S/π + D·NE·P(not good))`.
-/

namespace Pool.P0098

attribute [local instance] Pool.P0082.coinFintype

variable {ι : Type} [LinearOrder ι] [Fintype ι] {E thr0 : ι → ℕ} {D : ℕ} {Bt : ℕ → ℕ} {L : ℕ}
  {NE Lt K Lv : ℕ}

/-- Coin probabilities on P0082's array: `ps` on sampling slots, `q` on filter slots. -/
def pC (ps q : ℝ) : SlotC NE D Lt K × ι → ℝ
  | (Sum.inl _, _) => ps
  | (Sum.inr _, _) => q

theorem pC_nonneg {ps q : ℝ} (hps : 0 ≤ ps) (hq : 0 ≤ q) (x : SlotC NE D Lt K × ι) : 0 ≤ pC ps q x := by
  obtain ⟨s, c⟩ := x; cases s <;> simp [pC, hps, hq]

theorem pC_le_one {ps q : ℝ} (hps : ps ≤ 1) (hq : q ≤ 1) (x : SlotC NE D Lt K × ι) : pC ps q x ≤ 1 := by
  obtain ⟨s, c⟩ := x; cases s <;> simp [pC, hps, hq]

open Classical in
/-- **Opportunity probability under PR23's per-thread schedule.** With `lev = levTh L Bt` (P0085), the
opportunity of a copy (sampling bit true, filter bits false on its clock slots) has probability at least
`ps·(1 − q)^{K·D·(2L + NE/2^L + 1)}`. -/
theorem piS_oppSet_ge {ps q : ℝ} (hps : 0 ≤ ps) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hB : BtHyp D Bt) {c : ι}
    (hc : E c < NE) (hent : Bt (thr0 c) ∣ E c) (hthr : thr0 c < D) :
    ps * (1 - q) ^ (K * (D * (2 * L + NE / 2 ^ L + 1))) ≤
      piS (pC (NE := NE) (D := D) (Lt := Lt) (K := K) ps q)
        (oppSet E thr0 D Bt (Pool.P0085.levTh L Bt) NE Lt K c hc) oppVal := by
  set lev := Pool.P0085.levTh L Bt
  set X : Finset (Fin NE × Fin D × Fin (Lt + 1) × Fin K) := Finset.univ.filter fun s =>
    (s.2.1 : ℕ) = curT E thr0 D Bt c s.1 ∧ Pool.P0081.InSlotsT E thr0 D Bt lev c s.1 s.2.2.1 with hX
  have hnot : (Sum.inl ⟨E c, hc⟩, c) ∉ X.image fun s => ((Sum.inr s : SlotC NE D Lt K), c) := by
    simp
  have hopp : oppSet E thr0 D Bt lev NE Lt K c hc =
      insert (Sum.inl ⟨E c, hc⟩, c) (X.image fun s => ((Sum.inr s : SlotC NE D Lt K), c)) := rfl
  unfold piS
  rw [hopp, Finset.prod_insert hnot, Finset.prod_image (fun s _ s' _ h => by simpa using h)]
  have h1 : cw (pC (NE := NE) (D := D) (Lt := Lt) (K := K) ps q (Sum.inl ⟨E c, hc⟩, c))
      (oppVal (NE := NE) (D := D) (Lt := Lt) (K := K) (Sum.inl ⟨E c, hc⟩, c)) = ps := by
    simp [cw, pC, oppVal]
  have h2 : ∀ s ∈ X, cw (pC (NE := NE) (D := D) (Lt := Lt) (K := K) ps q ((Sum.inr s : SlotC NE D Lt K), c))
      (oppVal (NE := NE) (D := D) (Lt := Lt) (K := K) ((Sum.inr s : SlotC NE D Lt K), c)) = 1 - q := by
    intro s _; simp [cw, pC, oppVal]
  rw [h1, Finset.prod_congr rfl h2, Finset.prod_const]
  -- the number of slot coordinates
  have hcard : X.card ≤ K * (D * (2 * L + NE / 2 ^ L + 1)) := by
    have hinj : Set.InjOn (fun s : Fin NE × Fin D × Fin (Lt + 1) × Fin K => ((s.1.val, s.2.2.1.val), s.2.2.2.val))
        (X : Set (Fin NE × Fin D × Fin (Lt + 1) × Fin K)) := by
      rintro ⟨a1, r1, l1, k1⟩ h1 ⟨a2, r2, l2, k2⟩ h2 heq
      simp only [hX, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at h1 h2
      simp only [Prod.mk.injEq] at heq
      obtain ⟨⟨ha, hl⟩, hk⟩ := heq
      have ha' : a1 = a2 := Fin.ext ha
      subst ha'
      have hr : r1 = r2 := Fin.ext (by rw [h1.1, h2.1])
      subst hr
      rw [Fin.ext hl, Fin.ext hk]
    calc X.card ≤ ((Pool.P0085.slotsT E thr0 D Bt L NE c) ×ˢ (range K)).card := by
          apply card_le_card_of_injOn _ (fun s hs => ?_) hinj
          simp only [hX, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hs
          simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio, mem_coe]
          exact ⟨Pool.P0085.mem_slotsT s.1.2 hs.2, s.2.2.2.2⟩
      _ = (Pool.P0085.slotsT E thr0 D Bt L NE c).card * K := by rw [card_product, card_range]
      _ ≤ (D * (2 * L + NE / 2 ^ L + 1)) * K :=
          Nat.mul_le_mul_right K (Pool.P0085.card_slotsT_le hB hent hthr)
      _ = K * (D * (2 * L + NE / 2 ^ L + 1)) := Nat.mul_comm _ _
  have h0 : (0 : ℝ) ≤ 1 - q := by linarith
  have hpow := pow_le_pow_of_le_one h0 (by linarith) hcard
  exact mul_le_mul_of_nonneg_left hpow hps

open Classical in
/-- Bad walk points of all threads are P0082's bad opportunities. -/
theorem sum_nBad_le (cu : ℕ → ι → ℝ) (θ : ℝ) (R Lv : ℕ) (lev : ℕ → ℕ → ℕ) (cstar : ℕ → ℕ → ι)
    (ω : SlotC NE D Lt K × ι → Bool) :
    ∑ j ∈ Finset.range D, (Pool.P0057.nBad NE Bt (Pool.P0086.evW E thr0 (Pool.P0061.cumL cu) θ R K D Lv Bt lev NE
        cstar (ωsC E NE D Lt K ω) (φC NE D Lt K ω)) j : ℝ) ≤
      (#{ja : Fin D × Fin NE | Bt ja.1 ∣ ja.2 ∧ ωsC E NE D Lt K ω (cstar ja.1 ja.2) = false ∧
        evict E thr0 (Pool.P0061.cumL cu) θ R K D Lv Bt lev NE cstar (ωsC E NE D Lt K ω) (φC NE D Lt K ω)
          ja.1 ja.2 = none} : ℝ) := by
  set ev := Pool.P0086.evW E thr0 (Pool.P0061.cumL cu) θ R K D Lv Bt lev NE cstar (ωsC E NE D Lt K ω)
    (φC NE D Lt K ω)
  set P : ℕ → ℕ → Prop := fun j a => Bt j ∣ a ∧ ωsC E NE D Lt K ω (cstar j a) = false ∧
    evict E thr0 (Pool.P0061.cumL cu) θ R K D Lv Bt lev NE cstar (ωsC E NE D Lt K ω) (φC NE D Lt K ω) j a = none
  have hgrid : (#{ja : Fin D × Fin NE | P ja.1 ja.2} : ℝ) =
      ∑ j ∈ Finset.range D, (((Finset.range NE).filter (fun a => P j a)).card : ℝ) := by
    rw [Finset.card_filter]
    push_cast
    rw [Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range (fun i => (((Finset.range NE).filter
      (fun a => P i a)).card : ℝ))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.card_filter, ← Fin.sum_univ_eq_sum_range (fun a => if P i a then 1 else 0)]
    push_cast; rfl
  refine le_trans ?_ (le_of_eq hgrid.symm)
  refine Finset.sum_le_sum fun j hj => ?_
  rw [Finset.mem_range] at hj
  unfold Pool.P0057.nBad
  exact_mod_cast Finset.card_le_card fun a ha => by
    simp only [Finset.mem_filter, Finset.mem_range] at ha ⊢
    obtain ⟨haN, hd, hnone⟩ := ha
    refine ⟨haN, hd, ?_⟩
    have hnone' : Pool.P0086.evW E thr0 (Pool.P0061.cumL cu) θ R K D Lv Bt lev NE cstar (ωsC E NE D Lt K ω)
        (φC NE D Lt K ω) a j = none := hnone
    unfold Pool.P0086.evW at hnone'
    rw [if_pos (show j < D ∧ Bt j ∣ a ∧ a < NE from ⟨hj, hd, haN⟩)] at hnone'
    by_cases hs : ωsC E NE D Lt K ω (cstar j a) = true
    · rw [if_pos hs] at hnone'; simp at hnone'
    · rw [if_neg hs] at hnone'; exact ⟨by simpa using hs, hnone'⟩

open Classical in
/-- **Expected regret of the threaded K-query Peng–Rubinstein baseline** (abstract learner, PR23's per-thread
schedule `levTh`, coins of P0082's array with sampling probability `ps` and filter probability `q`). If epoch lengths
at most double from one thread to the next and the learner is within `α + β·len` of every present copy on every
interval (P0086's hypothesis) and within `Bep` of `i*` per unit, then
`E[Σ (A − g)] ≤ (θ + Rα)·NE/Bt 0 + β·NE + (2(θ + Rα) + Bep)·(D·Lv·S/π + D·NE·P(some pool at NE ≥ S))`,
with `π = ps·(1 − q)^{K·D·(2L + NE/2^L + 1)}`. -/
theorem expected_bound (hB : BtHyp D Bt) (hLv : 0 < Lv) (hlev : ∀ r a, Pool.P0085.levTh L Bt r a + 1 < Lv)
    (hT : Bt 0 ∣ NE) (hdy : ∀ j, j + 1 < D → Bt j ≤ 2 * Bt (j + 1))
    (cu : ℕ → ι → ℝ) (θ : ℝ) (R : ℕ) (cstar : ℕ → ℕ → ι)
    (hE : ∀ j a, j ≤ D - 1 → Bt j ∣ a → a < NE → E (cstar j a) = a)
    (hthr : ∀ j a, j ≤ D - 1 → Bt j ∣ a → a < NE → thr0 (cstar j a) = j)
    (g : ℕ → ℝ) (hg : ∀ j a u, j ≤ D - 1 → Bt j ∣ a → a < NE → cu u (cstar j a) = g u)
    (A : (SlotC NE D Lt K × ι → Bool) → ℕ → ℝ) (α β Bep : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hθ : 0 ≤ θ)
    (hR1 : 1 ≤ R) (hBep0 : 0 ≤ Bep)
    (hA : ∀ ω f s s', s ≤ s' → (∀ u, s ≤ u → u < s' → ∃ r ℓ, f ∈ startPools E thr0 D Lv Bt (ωsC E NE D Lt K ω) u
      (tpools E thr0 (Pool.P0061.cumL cu) θ R K D Lv Bt (Pool.P0085.levTh L Bt) (ωsC E NE D Lt K ω)
        (φC NE D Lt K ω) u) r ℓ) →
      ∑ u ∈ Finset.Ico s s', A ω u ≤ ∑ u ∈ Finset.Ico s s', cu u f + α + β * ((s' - s : ℕ) : ℝ))
    (hBep : ∀ ω u, A ω u - g u ≤ Bep)
    {ps q : ℝ} (hps0 : 0 < ps) (hps1 : ps ≤ 1) (hq0 : 0 ≤ q) (hq1 : q < 1) (S : ℕ) :
    ∑ ω, wtv (pC (NE := NE) (D := D) (Lt := Lt) (K := K) (ι := ι) ps q) ω *
        ∑ u ∈ Finset.range NE, (A ω u - g u) ≤
      (θ + R * α) * NE / Bt 0 + β * NE + (2 * (θ + R * α) + Bep) *
        ((D * Lv * S : ℝ) / (ps * (1 - q) ^ (K * (D * (2 * L + NE / 2 ^ L + 1)))) + D * NE *
          ∑ ω, wtv (pC (NE := NE) (D := D) (Lt := Lt) (K := K) (ι := ι) ps q) ω *
            (if ∀ r < D, ∀ ℓ < Lv, (tpools E thr0 (Pool.P0061.cumL cu) θ R K D Lv Bt (Pool.P0085.levTh L Bt)
              (ωsC E NE D Lt K ω) (φC NE D Lt K ω) NE r ℓ).card + 1 ≤ S then 0 else 1)) := by
  have hD := hB.hD
  set p := pC (NE := NE) (D := D) (Lt := Lt) (K := K) (ι := ι) ps q with hp
  set π := ps * (1 - q) ^ (K * (D * (2 * L + NE / 2 ^ L + 1))) with hπdef
  set θ' := θ + R * α with hθ'
  have hθ'0 : 0 ≤ θ' := by have : (0 : ℝ) ≤ R := Nat.cast_nonneg _; positivity
  have hp0 : ∀ x, 0 ≤ p x := pC_nonneg hps0.le hq0
  have hp1 : ∀ x, p x ≤ 1 := pC_le_one hps1 hq1.le
  have hw : ∀ ω, 0 ≤ wtv p ω := wtv_nonneg hp0 hp1
  have hπ : 0 < π := by
    have : (0 : ℝ) < 1 - q := by linarith
    positivity
  have hπ1 : π ≤ 1 := by
    have h1 : (1 - q) ^ (K * (D * (2 * L + NE / 2 ^ L + 1))) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    calc π ≤ 1 * 1 := mul_le_mul hps1 h1 (by positivity) zero_le_one
      _ = 1 := one_mul 1
  -- per-run bound
  set bad : (SlotC NE D Lt K × ι → Bool) → ℝ := fun ω =>
    (#{ja : Fin D × Fin NE | Bt ja.1 ∣ ja.2 ∧ ωsC E NE D Lt K ω (cstar ja.1 ja.2) = false ∧
      evict E thr0 (Pool.P0061.cumL cu) θ R K D Lv Bt (Pool.P0085.levTh L Bt) NE cstar (ωsC E NE D Lt K ω)
        (φC NE D Lt K ω) ja.1 ja.2 = none} : ℝ) with hbad
  have hrun : ∀ ω, ∑ u ∈ Finset.range NE, (A ω u - g u) ≤ θ' * NE / Bt 0 + β * NE + (2 * θ' + Bep) * bad ω := by
    intro ω
    have h1 := Pool.P0086.run_bound_closed (θ := θ) (R := R) (K := K) hB hLv hlev hT cu cstar hE hthr g hg
      (ωsC E NE D Lt K ω) (φC NE D Lt K ω) (A ω) α β Bep hα hβ hθ hR1 hBep0 (hA ω) (hBep ω)
    simp only at h1
    set H := Pool.P0057.nBad NE Bt (Pool.P0086.evW E thr0 (Pool.P0061.cumL cu) θ R K D Lv Bt (Pool.P0085.levTh L Bt)
      NE cstar (ωsC E NE D Lt K ω) (φC NE D Lt K ω)) with hH
    have hsum := sum_nBad_le (E := E) (thr0 := thr0) (D := D) (Bt := Bt) (NE := NE) (Lt := Lt) (K := K) cu θ R Lv (Pool.P0085.levTh L Bt)
      cstar ω
    rw [← hH] at hsum
    have hH0 : ∀ j, (0 : ℝ) ≤ H j := fun j => Nat.cast_nonneg _
    have hD1 : D = (D - 1) + 1 := by omega
    have hsplit : ∑ j ∈ Finset.range D, (H j : ℝ) = ∑ j ∈ Finset.range (D - 1), (H j : ℝ) + H (D - 1) := by
      conv_lhs => rw [hD1]
      rw [Finset.sum_range_succ]
    have hratio : ∑ j ∈ Finset.range (D - 1), (Bt j : ℝ) * H j / Bt (j + 1) ≤
        2 * ∑ j ∈ Finset.range (D - 1), (H j : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      rw [Finset.mem_range] at hj
      have hpos : (0 : ℝ) < Bt (j + 1) := by exact_mod_cast hB.pos (j + 1)
      have hle : (Bt j : ℝ) ≤ 2 * Bt (j + 1) := by exact_mod_cast hdy j (by omega)
      rw [div_le_iff₀ hpos]
      nlinarith [hH0 j]
    have hlast : ((Bt (D - 1) * H (D - 1) : ℕ) : ℝ) = H (D - 1) := by
      rw [hB.last]; push_cast; ring
    rw [hlast] at h1
    have hbad' : ∑ j ∈ Finset.range (D - 1), (H j : ℝ) + H (D - 1) ≤ bad ω := hsplit ▸ hsum
    have hs0 : 0 ≤ ∑ j ∈ Finset.range (D - 1), (H j : ℝ) := Finset.sum_nonneg fun j _ => hH0 j
    have e1 : θ' * (NE / Bt 0 + ∑ j ∈ Finset.range (D - 1), (Bt j : ℝ) * H j / Bt (j + 1)) ≤
        θ' * NE / Bt 0 + θ' * (2 * ∑ j ∈ Finset.range (D - 1), (H j : ℝ)) := by
      rw [mul_add, mul_div_assoc]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hratio hθ'0)
    have e2 : θ' * (2 * ∑ j ∈ Finset.range (D - 1), (H j : ℝ)) + Bep * H (D - 1) ≤ (2 * θ' + Bep) * bad ω := by
      nlinarith [hH0 (D - 1)]
    linarith
  -- expectation
  have hcount := count_bad (C := Pool.P0061.cumL cu) (θ := θ) (R := R) (K := K) hB hLv hlev cstar hE hthr p hp0 hp1
    π hπ hπ1 (fun j a h => by
      have hEa := hE j a (by omega) h a.2
      have hthra := hthr j a (by omega) h a.2
      exact piS_oppSet_ge hps0.le hq0 hq1.le hB (by rw [hEa]; exact a.2) (by rw [hthra, hEa]; exact h)
        (by rw [hthra]; exact j.2)) S
  have hsumw : ∑ ω, wtv p ω = 1 := by convert sum_wtv p
  have hW0 : 0 ≤ 2 * θ' + Bep := by positivity
  calc ∑ ω, wtv p ω * ∑ u ∈ Finset.range NE, (A ω u - g u)
      ≤ ∑ ω, wtv p ω * (θ' * NE / Bt 0 + β * NE + (2 * θ' + Bep) * bad ω) :=
        Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hrun ω) (hw ω)
    _ = (θ' * NE / Bt 0 + β * NE) + (2 * θ' + Bep) * ∑ ω, wtv p ω * bad ω := by
        rw [show ∑ ω, wtv p ω * (θ' * NE / Bt 0 + β * NE + (2 * θ' + Bep) * bad ω) =
            (∑ ω, wtv p ω) * (θ' * NE / Bt 0 + β * NE) + (2 * θ' + Bep) * ∑ ω, wtv p ω * bad ω by
          rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun ω _ => by ring, hsumw, one_mul]
    _ ≤ (θ' * NE / Bt 0 + β * NE) + (2 * θ' + Bep) * ((D * Lv * S : ℝ) / π + D * NE * ∑ ω, wtv p ω *
          (if ∀ r < D, ∀ ℓ < Lv, (tpools E thr0 (Pool.P0061.cumL cu) θ R K D Lv Bt (Pool.P0085.levTh L Bt)
            (ωsC E NE D Lt K ω) (φC NE D Lt K ω) NE r ℓ).card + 1 ≤ S then 0 else 1)) := by
        gcongr
    _ = _ := by ring

end Pool.P0098
