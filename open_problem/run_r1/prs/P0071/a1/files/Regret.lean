import Pool.P0071.Coins

/-!
# One-level K-query pool baseline, regret side (2/2): per-run walk bound and expected regret

* `piS_ge`: the opportunity has probability `≥ ps(1−q)^{K(2L+NE/2^L+1)}`.
* `evW`: eviction data of the one-level walk for the copies of the comparator `istar`: a sampled copy is followed in
  the actual run (dropped ⇒ certificate; never dropped ⇒ present to the end); an unsampled one through the forced
  run (dropped ⇒ P0061 `cert_transfer`; never dropped ⇒ a bad epoch).
* `run_bound`: on a run whose sub-pools stay `≤ S`, regret `≤ (θ+Rh)·NE + Bep·#{forced survivors}`.
* `cap_surv`: at most `(L+2)(S+1)` realized survivors (levels are `≤ L+1`, `lvl_le`).
* `expected_bound` (main): expected regret over the coin law `≤ (θ+Rh)·NE + Bep·(L+2)(S+1)/π + Bep·NE·P(not good)`,
  via P0048 `forced_count_card`; `notGood_eq`: the last probability is P0063's bad-run probability.
-/

open Finset Pool.P0030 Pool.P0034 Pool.P0042 Pool.P0052 Pool.P0061 Pool.P0062 Pool.P0048

namespace Pool.P0071



variable {n NE L K : ℕ}

section Prob

/-- Coin probabilities on the uncurried array. -/
def pJ (ps q : ℝ) : J n NE L K → ℝ := fun x => Pool.P0063.qOf K ps q x.1 x.2

/-- **Opportunity probability.** The forced coordinates of a copy have probability at least
`ps · (1 - q)^(K (2L + NE/2^L + 1))`. -/
theorem piS_ge {ps q : ℝ} (hps : 0 ≤ ps) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (c : Copy n NE) :
    ps * (1 - q) ^ (K * (2 * L + NE / 2 ^ L + 1)) ≤ piS (pJ (L := L) (K := K) ps q) (Sopp c) vopp := by
  classical
  unfold piS
  rw [← prod_filter_mul_prod_filter_not (Sopp c) (fun x => x.1.isLeft)]
  have hA : (Sopp (L := L) (K := K) c).filter (fun x => x.1.isLeft) =
      {(Sum.inl ⟨ent n NE c, ent_lt c⟩, c)} := by
    ext ⟨s, c'⟩
    cases s with
    | inl a =>
      simp only [Sopp, mem_filter, mem_univ, true_and, Sum.isLeft_inl, and_true, mem_singleton,
        Prod.mk.injEq, Sum.inl.injEq]
      constructor
      · rintro ⟨rfl, h⟩; exact ⟨Fin.ext h, rfl⟩
      · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
    | inr x => simp
  rw [hA, prod_singleton]
  have hB : ∀ x ∈ (Sopp (L := L) (K := K) c).filter (fun x => ¬ x.1.isLeft),
      cw (pJ ps q x) (vopp x) = 1 - q := by
    intro x hx
    obtain ⟨s, c'⟩ := x
    cases s with
    | inl a => simp at hx
    | inr y => simp [cw, pJ, vopp, Pool.P0063.qOf]
  rw [prod_congr rfl hB, prod_const]
  have hcard : ((Sopp (L := L) (K := K) c).filter (fun x => ¬ x.1.isLeft)).card ≤
      K * (2 * L + NE / 2 ^ L + 1) := by
    have hinj : Set.InjOn (fun x : J n NE L K => match x.1 with
        | Sum.inl _ => ((0, 0), (0 : ℕ))
        | Sum.inr (a', ℓ, k) => ((a'.val, ℓ.val), k.val))
        ((Sopp (L := L) (K := K) c).filter (fun x => ¬ x.1.isLeft)) := by
      rintro ⟨s1, c1⟩ h1 ⟨s2, c2⟩ h2 heq
      simp only [Sopp, coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at h1 h2
      cases s1 with
      | inl _ => simp at h1
      | inr y1 =>
        cases s2 with
        | inl _ => simp at h2
        | inr y2 =>
          obtain ⟨a1, ℓ1, k1⟩ := y1
          obtain ⟨a2, ℓ2, k2⟩ := y2
          simp only [Prod.mk.injEq] at heq
          obtain ⟨⟨h3, h4⟩, h5⟩ := heq
          obtain ⟨⟨rfl, -⟩, -⟩ := h1
          obtain ⟨⟨rfl, -⟩, -⟩ := h2
          simp only [Prod.mk.injEq, Sum.inr.injEq]
          refine ⟨⟨Fin.ext h3, Fin.ext h4, Fin.ext h5⟩, ?_⟩
          simp
    calc _ ≤ ((slots L (ent n NE c) NE) ×ˢ (range K)).card := by
          apply card_le_card_of_injOn _ (fun x hx => ?_) hinj
          obtain ⟨s, c'⟩ := x
          simp only [Sopp, coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx
          cases s with
          | inl _ => simp at hx
          | inr y =>
            obtain ⟨a', ℓ, k⟩ := y
            simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio, mem_coe]
            exact ⟨hx.1.2, k.2⟩
      _ = (slots L (ent n NE c) NE).card * K := by rw [card_product, card_range]
      _ ≤ (2 * L + NE / 2 ^ L + 1) * K := Nat.mul_le_mul_right K (card_slots_le L _ NE)
      _ = K * (2 * L + NE / 2 ^ L + 1) := Nat.mul_comm _ _
  have h0 : (0 : ℝ) ≤ 1 - q := by linarith
  have h1 : 1 - q ≤ (1 : ℝ) := by linarith
  have hpow := pow_le_pow_of_le_one h0 h1 hcard
  have hcw : cw (pJ (L := L) (K := K) ps q (Sum.inl ⟨ent n NE c, ent_lt c⟩, c))
      (vopp (L := L) (K := K) (Sum.inl ⟨ent n NE c, ent_lt c⟩, c)) = ps := by simp [cw, pJ, vopp, Pool.P0063.qOf]
  rw [hcw]
  exact mul_le_mul_of_nonneg_left hpow hps

theorem wtv_uncurry {ps q : ℝ} (ω2 : Pool.P0063.Slot NE L K → Copy n NE → Bool) :
    wtv (pJ ps q) (Function.uncurry ω2) = Pool.P0046.bw2 (Pool.P0063.qOf K ps q) ω2 := by
  unfold wtv Pool.P0046.bw2
  rw [Fintype.prod_prod_type]
  rfl

end Prob




variable {n NE L K : ℕ}

section Run

open Classical

variable (θ : ℝ) (R : ℕ) (ep : ℕ → Copy n NE → ℝ) (istar : Fin n)

/-- Sub-pools of the run driven by the coin vector `ω`. -/
noncomputable abbrev poolsω (ω : J n NE L K → Bool) : ℕ → ℕ → Finset (Copy n NE) :=
  pools (ent n NE) (cumL ep) θ R K (levPR L) (ωsOf ω) (φOf ω)

/-- Start pools of the run driven by `ω`. -/
noncomputable abbrev spω (ω : J n NE L K → Bool) : ℕ → ℕ → Finset (Copy n NE) :=
  startPool (ent n NE) (cumL ep) θ R K (levPR L) (ωsOf ω) (φOf ω)

/-- `c` is dropped at epoch `a'` in the run `ω`. -/
def DropAt (ω : J n NE L K → Bool) (c : Copy n NE) (a' : ℕ) : Prop :=
  a' < NE ∧ InP (spω θ R ep ω a') c ∧ ¬ InP (poolsω θ R ep ω (a' + 1)) c

/-- The run used for opportunity `c`: the actual one if `c` is sampled, otherwise the forced one. -/
noncomputable def runFor (ω : J n NE L K → Bool) (c : Copy n NE) : J n NE L K → Bool :=
  if ωsOf ω c then ω else force (Sopp c) vopp ω

/-- Eviction data of the walk for the copies of `istar`. -/
noncomputable def evW (ω : J n NE L K → Bool) (a : ℕ) : Option ℕ :=
  if ha : a < NE then
    if h : ∃ a', a ≤ a' ∧ DropAt θ R ep (runFor ω (cp ⟨a, ha⟩ istar)) (cp ⟨a, ha⟩ istar) a' then
      some (Nat.find h + 1)
    else if ωsOf ω (cp ⟨a, ha⟩ istar) then some NE else none
  else none

theorem inP_startPool_of_pools {ω : J n NE L K → Bool} {u : ℕ} {f : Copy n NE}
    (h : InP (poolsω θ R ep ω u) f) : InP (spω θ R ep ω u) f := by
  obtain ⟨j, hj⟩ := h
  refine ⟨j, ?_⟩
  simp only [spω, startPool, beforeMerge]
  by_cases hj0 : j = 0
  · subst hj0; rw [Function.update_self]; exact mem_union_left _ hj
  · rw [Function.update_of_ne hj0]; exact hj

/-- A sampled copy is in the start pool of its entry epoch. -/
theorem inP_sp_entry {ω : J n NE L K → Bool} {a : Fin NE} (h : ωsOf ω (cp a istar) = true) :
    InP (spω θ R ep ω a.val) (cp a istar) := by
  refine ⟨0, ?_⟩
  simp only [spω, startPool, beforeMerge, Function.update_self]
  refine mem_union_right _ ?_
  simp [newAt, ent_cp, h]

/-- Without a drop before `NE`, a copy present at `a` stays present until `NE`. -/
theorem present_of_no_drop {ω : J n NE L K → Bool} {c : Copy n NE} {a : ℕ} (haN : a < NE)
    (hin : InP (spω θ R ep ω a) c) (hnd : ¬ ∃ a', a ≤ a' ∧ DropAt θ R ep ω c a') :
    (∀ u, a ≤ u → u < NE → InP (spω θ R ep ω u) c) ∧ InP (poolsω θ R ep ω NE) c := by
  have key : ∀ d, a + d < NE → InP (poolsω θ R ep ω (a + d + 1)) c := by
    intro d hd
    by_contra hc
    obtain ⟨a', h1, h2, h3, h4⟩ := exists_first_drop (ent n NE) (cumL ep) θ R K (levPR L) hin d hc
    exact hnd ⟨a', h1, by omega, h3, h4⟩
  refine ⟨fun u hu huN => ?_, ?_⟩
  · rcases eq_or_lt_of_le hu with h | h
    · subst h; exact hin
    · have := key (u - a - 1) (by omega)
      rw [show a + (u - a - 1) + 1 = u by omega] at this
      exact inP_startPool_of_pools θ R ep this
  · have := key (NE - a - 1) (by omega)
    rwa [show a + (NE - a - 1) + 1 = NE by omega] at this

end Run




variable {n NE L K : ℕ}

section Run

open Classical

variable (θ : ℝ) (R : ℕ) (ep : ℕ → Copy n NE → ℝ) (istar : Fin n)
variable (g : ℕ → ℝ) (A : (J n NE L K → Bool) → ℕ → ℝ) (Rh Bep : ℝ) (S : ℕ)

/-- The survival event of opportunity `a` in a run: the copy is in the pools after `NE` epochs, and every sub-pool
of the run has at most `S + 1` copies. -/
def Surv (a : Fin NE) (ω : J n NE L K → Bool) : Prop :=
  InP (poolsω θ R ep ω NE) (cp a istar) ∧ ∀ u ≤ NE, ∀ ℓ, (poolsω θ R ep ω u ℓ).card ≤ S + 1

theorem nb_le {ω : J n NE L K → Bool} (hgood : ∀ u ≤ NE, ∀ ℓ, (poolsω θ R ep ω u ℓ).card ≤ S) :
    ((range NE).filter (fun a => evW θ R ep istar ω a = none)).card ≤
      (univ.filter (fun a : Fin NE => Surv θ R ep istar S a (force (Sopp (cp a istar)) vopp ω))).card := by
  classical
  refine le_trans (card_le_card (s := (range NE).filter (fun a => evW θ R ep istar ω a = none))
    (t := (univ.filter (fun a : Fin NE => Surv θ R ep istar S a (force (Sopp (cp a istar)) vopp ω))).image
      Fin.val) ?_) card_image_le
  intro a ha
  simp only [mem_filter, mem_range] at ha
  obtain ⟨haN, hev⟩ := ha
  simp only [mem_image, mem_filter, mem_univ, true_and]
  refine ⟨⟨a, haN⟩, ?_, rfl⟩
  unfold evW at hev
  rw [dif_pos haN] at hev
  split_ifs at hev with h1 h2
  have hns : ωsOf ω (cp ⟨a, haN⟩ istar) = false := by simpa using h2
  have hrun : runFor ω (cp ⟨a, haN⟩ istar) = force (Sopp (cp ⟨a, haN⟩ istar)) vopp ω := by
    simp [runFor, hns]
  rw [hrun] at h1
  set c := cp ⟨a, haN⟩ istar
  set ωf := force (Sopp (L := L) (K := K) c) vopp ω
  have hin : InP (spω θ R ep ωf a) c :=
    inP_sp_entry θ R ep istar (a := ⟨a, haN⟩) (ωsOf_force_self c ω)
  refine ⟨(present_of_no_drop θ R ep haN hin h1).2, fun u hu ℓ => ?_⟩
  have herase := pools_erase_of_passive (ent n NE) (cumL ep) θ R K (levPR L) c (ωsOf ωf) (ωsOf ω)
    (agreeOff_ωs c ω) hns (φOf ωf) (φOf ω) (passive_force (ent n NE) rfl _ θ R c ω)
    (fun a ℓ k => agreeOff_φ c ω a ℓ k) u ℓ
  have h1 := hgood u hu ℓ
  have h2 : (poolsω θ R ep ωf u ℓ).card ≤ ((poolsω θ R ep ωf u ℓ).erase c).card + 1 := by
    have := Finset.pred_card_le_card_erase (s := poolsω θ R ep ωf u ℓ) (a := c)
    omega
  simp only [poolsω] at h1 h2 ⊢
  rw [herase] at h2
  omega

theorem evW_spec {ω : J n NE L K → Bool} {a e : ℕ} (h : evW θ R ep istar ω a = some e) :
    ∃ haN : a < NE, a + 1 ≤ e ∧ e ≤ NE ∧
      ((∃ a', a ≤ a' ∧ DropAt θ R ep (runFor ω (cp ⟨a, haN⟩ istar)) (cp ⟨a, haN⟩ istar) a' ∧ e = a' + 1) ∨
       ((¬ ∃ a', a ≤ a' ∧ DropAt θ R ep ω (cp ⟨a, haN⟩ istar) a') ∧
         ωsOf ω (cp ⟨a, haN⟩ istar) = true ∧ e = NE)) := by
  unfold evW at h
  by_cases haN : a < NE
  · rw [dif_pos haN] at h
    refine ⟨haN, ?_⟩
    split_ifs at h with h1 h2
    · obtain rfl := Option.some.inj h
      have hs := Nat.find_spec h1
      refine ⟨by omega, hs.2.1, Or.inl ⟨_, hs.1, hs.2, rfl⟩⟩
    · obtain rfl := Option.some.inj h
      have hrun : runFor ω (cp ⟨a, haN⟩ istar) = ω := by simp [runFor, h2]
      rw [hrun] at h1
      exact ⟨by omega, le_rfl, Or.inr ⟨h1, h2, rfl⟩⟩
  · rw [dif_neg haN] at h; exact absurd h (by simp)

theorem hyp_evW (ω : J n NE L K → Bool) :
    Pool.P0049.Hyp 0 (fun _ => 1) NE (fun _ => evW θ R ep istar ω) where
  pos := fun _ => one_pos
  chain := fun _ => dvd_rfl
  T_dvd := one_dvd _
  ev_ge := fun j a e _ _ _ h => by obtain ⟨_, h1, -⟩ := evW_spec θ R ep istar h; omega
  ev_dvd := fun _ _ _ _ _ _ _ => one_dvd _
  ev_le0 := fun a e _ _ h => (evW_spec θ R ep istar h).2.2.1
  ev_le := fun j _ _ hj => by omega

/-- **Per-run regret of the one-level K-query baseline.** -/
theorem run_bound (hθ : 0 ≤ θ) (hRh : 0 ≤ Rh) (hBep : 0 ≤ Bep) (hg : ∀ u (a : Fin NE), ep u (cp a istar) = g u)
    (ω : J n NE L K → Bool)
    (hA : ∀ u f, InP (spω θ R ep ω u) f → A ω u ≤ ep u f + Rh) (hB : ∀ u, A ω u - g u ≤ Bep)
    (hgood : ∀ u ≤ NE, ∀ ℓ, (poolsω θ R ep ω u ℓ).card ≤ S) :
    ∑ u ∈ range NE, (A ω u - g u) ≤ (θ + Rh) * NE +
      Bep * (univ.filter (fun a : Fin NE => Surv θ R ep istar S a (force (Sopp (cp a istar)) vopp ω))).card := by
  have hw := sum_le_oneLevel (hyp_evW θ R ep istar ω) (fun u => A ω u - g u) hθ hRh hBep ?_ ?_
  · have hnb := nb_le θ R ep istar S hgood
    have : (((range NE).filter (fun a => evW θ R ep istar ω a = none)).card : ℝ) ≤
        (univ.filter (fun a : Fin NE => Surv θ R ep istar S a (force (Sopp (cp a istar)) vopp ω))).card := by
      exact_mod_cast hnb
    nlinarith
  · intro a e haT hev
    obtain ⟨haN, hae, heN, hcase⟩ := evW_spec θ R ep istar hev
    set c := cp ⟨a, haN⟩ istar with hc
    have hEc : ent n NE c = a := ent_cp n NE
    rw [sum_sub_distrib]
    rcases hcase with ⟨a', haa', hdrop, rfl⟩ | ⟨hnd, hs, heq⟩
    · obtain ⟨ha'N, hin, hout⟩ := hdrop
      by_cases hs : ωsOf ω c = true
      · have hrun : runFor ω c = ω := by simp [runFor, hs]
        rw [hrun] at hin hout
        obtain ⟨-, hcert⟩ := cert_actual (ent n NE) θ R K (levPR L) ep (A ω) Rh hin hout hA
        rw [hEc] at hcert
        have hgs : ∑ u ∈ Ico a (a' + 1), ep u c = ∑ u ∈ Ico a (a' + 1), g u :=
          sum_congr rfl fun u _ => hg u _
        linarith
      · have hns : ωsOf ω c = false := by simpa using hs
        have hrun : runFor ω c = force (Sopp c) vopp ω := by simp [runFor, hns]
        rw [hrun] at hin hout
        obtain ⟨-, hcert⟩ := cert_transfer (ent n NE) θ R K (levPR L) ep (A ω) Rh c
          (ωsOf (force (Sopp c) vopp ω)) (ωsOf ω) (agreeOff_ωs c ω) hns
          (φOf (force (Sopp c) vopp ω)) (φOf ω) (passive_force (ent n NE) rfl _ θ R c ω)
          (fun a ℓ k => agreeOff_φ c ω a ℓ k) hin hout hA
        rw [hEc] at hcert
        have hgs : ∑ u ∈ Ico a (a' + 1), ep u c = ∑ u ∈ Ico a (a' + 1), g u :=
          sum_congr rfl fun u _ => hg u _
        linarith
    · rw [heq]
      have hin : InP (spω θ R ep ω a) c := inP_sp_entry θ R ep istar (a := ⟨a, haN⟩) hs
      have hpres := (present_of_no_drop θ R ep haN hin hnd).1
      have h1 : ∑ u ∈ Ico a NE, A ω u ≤ ∑ u ∈ Ico a NE, (g u + Rh) := by
        apply sum_le_sum; intro u hu; rw [mem_Ico] at hu
        have := hA u c (hpres u hu.1 hu.2); rw [hg u] at this; exact this
      rw [sum_add_distrib, sum_const, Nat.card_Ico, nsmul_eq_mul] at h1
      nlinarith
  · intro a haT hev
    exact hB a

end Run




variable {n NE L K : ℕ}

section Run

open Classical

variable (θ : ℝ) (R : ℕ) (ep : ℕ → Copy n NE → ℝ) (istar : Fin n)
variable (g : ℕ → ℝ) (A : (J n NE L K → Bool) → ℕ → ℝ) (Rh Bep : ℝ) (S : ℕ)

theorem lvl_le (e : ℕ) : ∀ a, lvl (levPR L) e a ≤ L + 1 := by
  intro a
  induction a with
  | zero => simp [lvl]
  | succ a ih =>
    simp only [lvl]
    split_ifs
    · omega
    · have := levPR_le L a; omega
    · exact ih

/-- **Cap on realized survivors.** -/
theorem cap_surv (ω : J n NE L K → Bool) :
    (univ.filter (fun a : Fin NE => Surv θ R ep istar S a ω)).card ≤ (L + 2) * (S + 1) := by
  classical
  by_cases hs : ∃ a, Surv θ R ep istar S a ω
  · obtain ⟨a0, -, hsmall⟩ := hs
    have hsub : (univ.filter (fun a : Fin NE => Surv θ R ep istar S a ω)).image (fun a => cp a istar) ⊆
        (range (L + 2)).biUnion (fun ℓ => poolsω θ R ep ω NE ℓ) := by
      intro c hc
      simp only [mem_image, mem_filter, mem_univ, true_and] at hc
      obtain ⟨a, ⟨⟨j, hj⟩, -⟩, rfl⟩ := hc
      have hl := ((mem_level (ent n NE) (cumL ep) θ R K (levPR L) NE).1 j hj).2
      have := lvl_le (L := L) (ent n NE (cp a istar)) NE
      simp only [mem_biUnion, mem_range]
      exact ⟨j, by omega, hj⟩
    calc (univ.filter (fun a : Fin NE => Surv θ R ep istar S a ω)).card
        = ((univ.filter (fun a : Fin NE => Surv θ R ep istar S a ω)).image (fun a => cp a istar)).card :=
          (card_image_of_injective _ (cp_injective_left n NE)).symm
      _ ≤ ((range (L + 2)).biUnion (fun ℓ => poolsω θ R ep ω NE ℓ)).card := card_le_card hsub
      _ ≤ ∑ ℓ ∈ range (L + 2), (poolsω θ R ep ω NE ℓ).card := card_biUnion_le
      _ ≤ ∑ ℓ ∈ range (L + 2), (S + 1) := sum_le_sum fun ℓ _ => hsmall NE le_rfl ℓ
      _ = (L + 2) * (S + 1) := by simp
  · push Not at hs
    simp [hs]

/-- **Expected regret of the one-level K-query baseline, on the coin array.** -/
theorem expected_bound (hθ : 0 ≤ θ) (hRh : 0 ≤ Rh) (hBep : 0 ≤ Bep)
    (hg : ∀ u (a : Fin NE), ep u (cp a istar) = g u) {ps q : ℝ} (hps0 : 0 < ps) (hps1 : ps ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hA : ∀ ω u f, InP (spω θ R ep ω u) f → A ω u ≤ ep u f + Rh) (hB : ∀ ω u, A ω u - g u ≤ Bep) :
    ∑ ω : J n NE L K → Bool, wtv (pJ ps q) ω * ∑ u ∈ range NE, (A ω u - g u) ≤
      (θ + Rh) * NE + Bep * (((L + 2) * (S + 1) : ℕ) / (ps * (1 - q) ^ (K * (2 * L + NE / 2 ^ L + 1)))) +
      Bep * NE * ∑ ω : J n NE L K → Bool, wtv (pJ ps q) ω *
        (if ∀ u ≤ NE, ∀ ℓ, (poolsω θ R ep ω u ℓ).card ≤ S then 0 else 1) := by
  have hp0 : ∀ x, 0 ≤ pJ (L := L) (K := K) (n := n) (NE := NE) ps q x := by
    intro x; obtain ⟨s, c⟩ := x; cases s <;> simp [pJ, Pool.P0063.qOf] <;> linarith
  have hp1 : ∀ x, pJ (L := L) (K := K) (n := n) (NE := NE) ps q x ≤ 1 := by
    intro x; obtain ⟨s, c⟩ := x; cases s <;> simp [pJ, Pool.P0063.qOf] <;> linarith
  have hw0 : ∀ ω, 0 ≤ wtv (pJ (L := L) (K := K) (n := n) (NE := NE) ps q) ω := wtv_nonneg hp0 hp1
  set π := ps * (1 - q) ^ (K * (2 * L + NE / 2 ^ L + 1)) with hπ
  have hπpos : 0 < π := mul_pos hps0 (pow_pos (by linarith) _)
  have hpt : ∀ ω : J n NE L K → Bool, ∑ u ∈ range NE, (A ω u - g u) ≤
      (θ + Rh) * NE + Bep * ((univ.filter (fun a : Fin NE =>
        Surv θ R ep istar S a (force (Sopp (cp a istar)) vopp ω))).card : ℝ) +
      Bep * NE * (if ∀ u ≤ NE, ∀ ℓ, (poolsω θ R ep ω u ℓ).card ≤ S then 0 else 1) := by
    intro ω
    by_cases hgood : ∀ u ≤ NE, ∀ ℓ, (poolsω θ R ep ω u ℓ).card ≤ S
    · rw [if_pos hgood, mul_zero, add_zero]
      exact run_bound θ R ep istar g A Rh Bep S hθ hRh hBep hg ω (hA ω) (hB ω) hgood
    · rw [if_neg hgood, mul_one]
      have h1 : ∑ u ∈ range NE, (A ω u - g u) ≤ ∑ u ∈ range NE, Bep := sum_le_sum fun u _ => hB ω u
      simp only [sum_const, card_range, nsmul_eq_mul] at h1
      have h2 : (0 : ℝ) ≤ (θ + Rh) * NE := by positivity
      have h3 : (0 : ℝ) ≤ Bep * ((univ.filter (fun a : Fin NE =>
          Surv θ R ep istar S a (force (Sopp (cp a istar)) vopp ω))).card : ℝ) := by positivity
      nlinarith
  have hfc := forced_count_card (pJ (L := L) (K := K) ps q) hp0 hp1 (fun a : Fin NE => Sopp (cp a istar))
    (fun _ => vopp) (fun a ω => Surv θ R ep istar S a ω) (((L + 2) * (S + 1) : ℕ) : ℝ) π hπpos
    (fun a => piS_ge hps0.le hq0 hq1.le _)
    (fun ω => by
      have := cap_surv θ R ep istar S ω
      have h2 : (univ.filter (fun a : Fin NE => EvS (Sopp (cp a istar)) vopp ω ∧ Surv θ R ep istar S a ω)).card
          ≤ (univ.filter (fun a : Fin NE => Surv θ R ep istar S a ω)).card :=
        card_le_card (fun a ha => by simp only [mem_filter] at ha ⊢; exact ⟨ha.1, ha.2.2⟩)
      have h3 : ((#(univ.filter (fun a : Fin NE => EvS (Sopp (cp a istar)) vopp ω ∧ Surv θ R ep istar S a ω)) : ℕ) : ℝ)
          ≤ (((L + 2) * (S + 1) : ℕ) : ℝ) := Nat.cast_le.mpr (h2.trans this)
      convert h3 using 3
      ext a; simp)
  calc ∑ ω : J n NE L K → Bool, wtv (pJ ps q) ω * ∑ u ∈ range NE, (A ω u - g u)
      ≤ ∑ ω : J n NE L K → Bool, wtv (pJ ps q) ω * ((θ + Rh) * NE + Bep * ((univ.filter (fun a : Fin NE =>
          Surv θ R ep istar S a (force (Sopp (cp a istar)) vopp ω))).card : ℝ) +
          Bep * NE * (if ∀ u ≤ NE, ∀ ℓ, (poolsω θ R ep ω u ℓ).card ≤ S then 0 else 1)) :=
        sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hpt ω) (hw0 ω)
    _ = (θ + Rh) * NE * ∑ ω : J n NE L K → Bool, wtv (pJ ps q) ω +
        Bep * ∑ ω : J n NE L K → Bool, wtv (pJ ps q) ω * ((univ.filter (fun a : Fin NE =>
          Surv θ R ep istar S a (force (Sopp (cp a istar)) vopp ω))).card : ℝ) +
        Bep * NE * ∑ ω : J n NE L K → Bool, wtv (pJ ps q) ω *
          (if ∀ u ≤ NE, ∀ ℓ, (poolsω θ R ep ω u ℓ).card ≤ S then 0 else 1) := by
        simp only [mul_add, sum_add_distrib, mul_sum]
        congr 1; congr 1
        · exact sum_congr rfl fun ω _ => by ring
        · exact sum_congr rfl fun ω _ => by ring
        · exact sum_congr rfl fun ω _ => by ring
    _ ≤ _ := by
        rw [sum_wtv, mul_one]
        have := mul_le_mul_of_nonneg_left hfc hBep
        linarith

/-- The not-good term of `expected_bound` is exactly P0063's (curried) bad-run probability. -/
theorem notGood_eq {ps q : ℝ} :
    ∑ ω : J n NE L K → Bool, wtv (pJ ps q) ω *
        (if ∀ u ≤ NE, ∀ ℓ, (poolsω θ R ep ω u ℓ).card ≤ S then 0 else 1) =
      ∑ ω2 : Pool.P0063.Slot NE L K → Copy n NE → Bool, Pool.P0046.bw2 (Pool.P0063.qOf K ps q) ω2 *
        (if ∀ a ≤ NE, ∀ ℓ, ((pools (ent n NE) (cumL ep) θ R K (levPR L) (Pool.P0063.ωsOf (ent n NE) K ω2)
          (Pool.P0063.φOf K ω2) a ℓ).card : ℝ) ≤ S then 0 else 1) := by
  rw [← (Equiv.curry (Pool.P0063.Slot NE L K) (Copy n NE) Bool).symm.sum_comp]
  refine sum_congr rfl fun ω2 _ => ?_
  simp only [Equiv.curry_symm_apply]
  rw [wtv_uncurry]
  congr 1
  simp only [poolsω, ωsOf, φOf, Function.curry_uncurry, Nat.cast_le]
  exact if_congr Iff.rfl rfl rfl

end Run


end Pool.P0071
