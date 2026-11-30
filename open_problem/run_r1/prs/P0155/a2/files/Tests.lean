import Pool.P0155.RemPools

open Finset Pool.P0065 Pool.P0073 Pool.P0155

namespace Pool.P0155.Tests

variable {ι : Type*} [LinearOrder ι] [Fintype ι] (E thr0 : ι → ℕ) (C : ι → ℕ → ℝ) (θ : ℝ)
  (R K D Lv : ℕ) (Bt : ℕ → ℕ) (lev : ℕ → ℕ → ℕ) (ωs : ι → Bool) (φ : ℕ → ℕ → ℕ → Fin K → ι → Bool)

/-- Positive control: without removals the process is P0065's `tpools`. -/
example (a : ℕ) : tpoolsR E thr0 C θ R K D Lv Bt lev (fun _ _ => true) ωs φ a = tpools E thr0 C θ R K D Lv Bt lev ωs φ a :=
  tpoolsR_true E thr0 C θ R K D Lv Bt lev ωs φ a

/-- Without removals, `GoodRunR` is P0073's `GoodRunT`. -/
example (NE s0 : ℕ) (M0 ρ : ℝ) :
    GoodRunR E thr0 C θ R K D Lv Bt lev (fun _ _ => true) ωs φ NE s0 M0 ρ ↔
      GoodRunT E thr0 C θ R K D Lv Bt lev ωs φ NE s0 M0 ρ := by
  unfold GoodRunR GoodRunT
  simp only [tpoolsR_true, trim_true]

/-- Removals act: removing every copy at every unit leaves every pool empty. -/
example (a r ℓ : ℕ) : tpoolsR E thr0 C θ R K D Lv Bt lev (fun _ _ => false) ωs φ a r ℓ = ∅ := by
  cases a with
  | zero => rfl
  | succ a =>
    have htr : ∀ P : ℕ → ℕ → Finset ι, ∀ r j, trim (fun _ => false) P r j = ∅ := fun P r j => by
      ext c; simp [trim]
    simp only [tpoolsR]
    split_ifs
    · ext c
      simp only [Finset.notMem_empty, iff_false]
      intro hc
      obtain ⟨⟨j, hj⟩, -⟩ := mem_mergeUpTo _ _ ℓ c hc
      rw [htr] at hj; simp at hj
    · exact htr _ r ℓ

end Pool.P0155.Tests

namespace Pool.P0155.Tests2

open Finset Pool.P0065 Pool.P0073 Pool.P0042 Pool.P0046 Pool.P0030 Pool.P0155

variable {ι : Type} [LinearOrder ι] [Fintype ι] (E thr0 : ι → ℕ) (C : ι → ℕ → ℝ) (θ : ℝ)
  (R K D Lv : ℕ) (Bt : ℕ → ℕ) (lev : ℕ → ℕ → ℕ) {NE Lt : ℕ} (M0 : ℝ) (kk : ℕ)

open Classical in
/-- With fixed data and fixed removals the locality hypotheses hold trivially: P0073's setting with removals. -/
example (keep : ℕ → ι → Bool) {ps p : ℝ} (hps : 0 ≤ ps ∧ ps ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hE : Monotone E) (hD : 0 < D) (hLv : 0 < Lv) (hlev : ∀ r a, lev r a + 1 < Lv)
    (Tmax : ℝ) (hC : ∀ i a b, a ≤ b → b ≤ NE → 0 ≤ Lint C i a b ∧ Lint C i a b ≤ Tmax)
    (hR : 1 ≤ R) (hT : Tmax ≤ 2 ^ (R - 1) * θ) (hM0 : 16 * R ≤ M0) (hk : 4 * R * kk ≤ M0)
    (hp : p * (Real.exp 1 - 1) ≤ 1 / (32 * R)) (hlevLt : ∀ a < NE, ∀ r < D, lev r a ≤ Lt)
    (s0 : ℕ) (δs : ℝ)
    (hs : ∀ a r : ℕ, a < NE → r < D →
      ∑ F ∈ (Finset.univ.filter fun c => E c = a ∧ thr0 c = r).powerset,
        ps ^ F.card * (1 - ps) ^ ((Finset.univ.filter fun c => E c = a ∧ thr0 c = r).card - F.card) *
          (if s0 < F.card then 1 else 0) ≤ δs) :
    ∑ ω : SlotT NE D Lt K → ι → Bool, bw2 (qOfT K D ps p) ω *
        (if GoodRunR E thr0 C θ R K D Lv Bt lev keep (ωsOfT E K D ω)
            (φOfT K D ω) NE s0 M0 ((1 - 1 / (4 * R : ℝ)) ^ K) then 0 else 1)
      ≤ NE * D * δs + NE * D * (Lt + 1) * K * delta (Fintype.card ι) p R kk M0 :=
  prob_not_goodRunR E thr0 θ R K D Lv Bt lev M0 kk (fun _ => C) (fun _ => keep) hps hp0 hp1 hE hD hLv hlev
    (fun _ _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl) Tmax (fun _ => hC) hR hT hM0 hk hp hlevLt s0 δs hs

end Pool.P0155.Tests2

namespace Pool.P0155.Tests3

open Finset Pool.P0065 Pool.P0073 Pool.P0042 Pool.P0046 Pool.P0030 Pool.P0155

variable {ι : Type} [LinearOrder ι] [Fintype ι] (E : ι → ℕ) {NE Lt K D : ℕ}

/-- A genuinely coin-dependent removal rule satisfying `hKloc`: at unit `a`, keep exactly the copies whose
sampling coin is set (it reads the sampling coins of the array). -/
noncomputable def kSamp (ω : SlotT NE D Lt K → ι → Bool) (_a : ℕ) (c : ι) : Bool := ωsOfT E K D ω c

theorem kSamp_loc : ∀ (s0 : Fin NE × Fin D × Fin (Lt + 1) × Fin K) (ω ω' : SlotT NE D Lt K → ι → Bool),
    (∀ s, s ≠ Sum.inr s0 → ω s = ω' s) → ∀ a' ≤ (s0.1 : ℕ), kSamp E ω a' = kSamp E ω' a' := by
  intro s0 ω ω' h a' _
  funext c
  simp only [kSamp, ωsOfT_agree ω ω' s0 h]

/-- A second coin-dependent rule satisfying `hKloc`: at unit `a ≥ 1`, keep the copies whose filter bit `k0` at the
first iteration of thread `0`'s level-`0` merge at the end of unit `a − 1` is set (filter bits of an EARLIER unit). -/
noncomputable def kPrev (k0 : Fin K) (ω : SlotT NE D Lt K → ι → Bool) (a : ℕ) (c : ι) : Bool :=
  if a = 0 then true else φOfT K D ω 0 (a - 1) 0 k0 c

theorem kPrev_loc (k0 : Fin K) : ∀ (s0 : Fin NE × Fin D × Fin (Lt + 1) × Fin K) (ω ω' : SlotT NE D Lt K → ι → Bool),
    (∀ s, s ≠ Sum.inr s0 → ω s = ω' s) → ∀ a' ≤ (s0.1 : ℕ), kPrev k0 ω a' = kPrev k0 ω' a' := by
  intro s0 ω ω' h a' ha'
  funext c
  unfold kPrev
  split_ifs with h0
  · rfl
  · rw [φOfT_agree ω ω' s0 h 0 (a' - 1) 0 k0 (by omega)]

/-- **Negative control**: a removal rule that reads the iteration's OWN filter bits (thread `0`, level `0`,
iteration `0` of the merge at the end of the same unit) violates `hKloc`, as soon as the slot exists and `ι` is
nonempty. So `hKloc` is a real restriction. -/
theorem kOwn_not_loc (hNE : 0 < NE) (hD : 0 < D) (hK : 0 < K) (c0 : ι) :
    ¬ ∀ (s0 : Fin NE × Fin D × Fin (Lt + 1) × Fin K) (ω ω' : SlotT NE D Lt K → ι → Bool),
      (∀ s, s ≠ Sum.inr s0 → ω s = ω' s) → ∀ a' ≤ (s0.1 : ℕ),
        (fun a c => φOfT K D ω 0 a 0 ⟨0, hK⟩ c) a' = (fun a c => φOfT K D ω' 0 a 0 ⟨0, hK⟩ c) a' := by
  intro hloc
  classical
  set s0 : Fin NE × Fin D × Fin (Lt + 1) × Fin K := (⟨0, hNE⟩, ⟨0, hD⟩, ⟨0, Nat.succ_pos _⟩, ⟨0, hK⟩)
  let ω : SlotT NE D Lt K → ι → Bool := fun _ _ => false
  let ω' : SlotT NE D Lt K → ι → Bool := Function.update ω (Sum.inr s0) (fun _ => true)
  have hag : ∀ s, s ≠ Sum.inr s0 → ω s = ω' s := fun s hs => by
    simp only [ω', Function.update_of_ne hs]
  have h := congrFun (hloc s0 ω ω' hag 0 (Nat.zero_le _)) c0
  simp only at h
  rw [φOfT_eq ω ⟨0, hNE⟩ ⟨0, hD⟩ ⟨0, Nat.succ_pos _⟩ ⟨0, hK⟩,
    φOfT_eq ω' ⟨0, hNE⟩ ⟨0, hD⟩ ⟨0, Nat.succ_pos _⟩ ⟨0, hK⟩] at h
  simp [ω', ω, s0] at h

variable (thr0 : ι → ℕ) (C : ι → ℕ → ℝ) (θ : ℝ) (R Lv : ℕ) (Bt : ℕ → ℕ) (lev : ℕ → ℕ → ℕ) (M0 : ℝ) (kk : ℕ)

open Classical in
/-- `prob_not_goodRunR` instantiated with the coin-dependent removal rule `kSamp` (fixed cover data): the
locality hypothesis `hKloc` is discharged by `kSamp_loc`, not by `rfl`. -/
example {ps p : ℝ} (hps : 0 ≤ ps ∧ ps ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hE : Monotone E) (hD : 0 < D) (hLv : 0 < Lv) (hlev : ∀ r a, lev r a + 1 < Lv)
    (Tmax : ℝ) (hC : ∀ i a b, a ≤ b → b ≤ NE → 0 ≤ Lint C i a b ∧ Lint C i a b ≤ Tmax)
    (hR : 1 ≤ R) (hT : Tmax ≤ 2 ^ (R - 1) * θ) (hM0 : 16 * R ≤ M0) (hk : 4 * R * kk ≤ M0)
    (hp : p * (Real.exp 1 - 1) ≤ 1 / (32 * R)) (hlevLt : ∀ a < NE, ∀ r < D, lev r a ≤ Lt)
    (s0 : ℕ) (δs : ℝ)
    (hs : ∀ a r : ℕ, a < NE → r < D →
      ∑ F ∈ (Finset.univ.filter fun c => E c = a ∧ thr0 c = r).powerset,
        ps ^ F.card * (1 - ps) ^ ((Finset.univ.filter fun c => E c = a ∧ thr0 c = r).card - F.card) *
          (if s0 < F.card then 1 else 0) ≤ δs) :
    ∑ ω : SlotT NE D Lt K → ι → Bool, bw2 (qOfT K D ps p) ω *
        (if GoodRunR E thr0 C θ R K D Lv Bt lev (kSamp E ω) (ωsOfT E K D ω)
            (φOfT K D ω) NE s0 M0 ((1 - 1 / (4 * R : ℝ)) ^ K) then 0 else 1)
      ≤ NE * D * δs + NE * D * (Lt + 1) * K * delta (Fintype.card ι) p R kk M0 :=
  prob_not_goodRunR E thr0 θ R K D Lv Bt lev M0 kk (fun _ => C) (kSamp E) hps hp0 hp1 hE hD hLv hlev
    (fun _ _ _ _ _ _ _ => rfl) (kSamp_loc E) Tmax (fun _ => hC) hR hT hM0 hk hp hlevLt s0 δs hs

end Pool.P0155.Tests3
