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
