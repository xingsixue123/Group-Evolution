import Pool.P0186.OutMix
import Pool.P0181.Proc

/-!
# Walk outcomes read only the update rule before the horizon
-/

namespace Pool.P0270

open Finset Pool.P0156 Pool.P0065 Pool.P0168 Pool.P0186

variable {ι : Type} [LinearOrder ι] [Fintype ι] (E : ι → ℕ) (thr0 : ι → ℕ) (θ : ℝ)
  (R K D Lv : ℕ) (Bt : ℕ → ℕ) (lev : ℕ → ℕ → ℕ) (aux0 : Finset ι)

/-- `gRun` up to `T` reads the update rule only at units `< T`. -/
theorem gRun_le_congr {upd upd' : ℕ → (ℕ → ℕ → Finset ι) → (ι → ℕ → ℝ) → Finset ι → (ι → ℝ) × Finset ι}
    (ωs : ι → Bool) (φ : ℕ → ℕ → ℕ → Fin K → ι → Bool) {T : ℕ} (h : ∀ a < T, upd a = upd' a) (y : ℕ)
    (hy : y ≤ T) :
    gRun E thr0 θ R K D Lv Bt lev upd aux0 ωs φ y = gRun E thr0 θ R K D Lv Bt lev upd' aux0 ωs φ y :=
  Pool.P0181.gRun_congr_upd E thr0 θ R K D Lv Bt lev aux0 ωs φ y (fun a' ha' => h a' (by omega))

theorem find_congr {p q : ℕ → Prop} [DecidablePred p] [DecidablePred q] [Decidable (∃ y, p y)]
    [Decidable (∃ y, q y)] (h : p = q) :
    (if hp : ∃ y, p y then some (Nat.find hp) else none) = (if hq : ∃ y, q y then some (Nat.find hq) else none) := by
  subst h
  congr 1
  funext hp
  congr 2

theorem aRet_congr {upd upd' : ℕ → (ℕ → ℕ → Finset ι) → (ι → ℕ → ℝ) → Finset ι → (ι → ℝ) × Finset ι}
    (T : ℕ) (ωs : ι → Bool) (φ : ℕ → ℕ → ℕ → Fin K → ι → Bool) (h : ∀ a < T, upd a = upd' a) (c : ι) :
    aRet E thr0 θ R K D Lv Bt lev upd aux0 T ωs φ c = aRet E thr0 θ R K D Lv Bt lev upd' aux0 T ωs φ c := by
  have hP : (fun y => E c < y ∧ y ≤ T ∧ c ∈ (gRun E thr0 θ R K D Lv Bt lev upd aux0 ωs φ y).aux) =
      (fun y => E c < y ∧ y ≤ T ∧ c ∈ (gRun E thr0 θ R K D Lv Bt lev upd' aux0 ωs φ y).aux) := by
    funext y
    apply propext
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, by rw [← gRun_le_congr E thr0 θ R K D Lv Bt lev aux0 ωs φ h y h2]; exact h3⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, by rw [gRun_le_congr E thr0 θ R K D Lv Bt lev aux0 ωs φ h y h2]; exact h3⟩
  classical
  unfold aRet
  exact find_congr hP

theorem aRem_congr {upd upd' : ℕ → (ℕ → ℕ → Finset ι) → (ι → ℕ → ℝ) → Finset ι → (ι → ℝ) × Finset ι}
    (T : ℕ) (ωs : ι → Bool) (φ : ℕ → ℕ → ℕ → Fin K → ι → Bool) (h : ∀ a < T, upd a = upd' a) (c : ι) :
    aRem E thr0 θ R K D Lv Bt lev upd aux0 T ωs φ c = aRem E thr0 θ R K D Lv Bt lev upd' aux0 T ωs φ c := by
  have hP : (fun y => E c < y ∧ y ≤ T ∧ ¬ ∃ r ℓ, c ∈ (gRun E thr0 θ R K D Lv Bt lev upd aux0 ωs φ y).pools r ℓ) =
      (fun y => E c < y ∧ y ≤ T ∧ ¬ ∃ r ℓ, c ∈ (gRun E thr0 θ R K D Lv Bt lev upd' aux0 ωs φ y).pools r ℓ) := by
    funext y
    apply propext
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, by rw [← gRun_le_congr E thr0 θ R K D Lv Bt lev aux0 ωs φ h y h2]; exact h3⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, by rw [gRun_le_congr E thr0 θ R K D Lv Bt lev aux0 ωs φ h y h2]; exact h3⟩
  classical
  unfold aRem
  exact find_congr hP

theorem outA_congr {upd upd' : ℕ → (ℕ → ℕ → Finset ι) → (ι → ℕ → ℝ) → Finset ι → (ι → ℝ) × Finset ι}
    (jmax T : ℕ) (ωs : ι → Bool) (φ : ℕ → ℕ → ℕ → Fin K → ι → Bool) (h : ∀ a < T, upd a = upd' a) (c : ι) :
    outA E thr0 θ R K D Lv Bt lev upd aux0 jmax T ωs φ c = outA E thr0 θ R K D Lv Bt lev upd' aux0 jmax T ωs φ c := by
  unfold outA
  rw [aRet_congr E thr0 θ R K D Lv Bt lev aux0 T ωs φ h c, aRem_congr E thr0 θ R K D Lv Bt lev aux0 T ωs φ h c]

theorem retT_congr {upd upd' : ℕ → (ℕ → ℕ → Finset ι) → (ι → ℕ → ℝ) → Finset ι → (ι → ℝ) × Finset ι}
    (T : ℕ) (ωs : ι → Bool) (φ : ℕ → ℕ → ℕ → Fin K → ι → Bool) (h : ∀ a < T, upd a = upd' a) (c : ι) :
    retT E thr0 θ R K D Lv Bt lev upd aux0 T ωs φ c = retT E thr0 θ R K D Lv Bt lev upd' aux0 T ωs φ c := by
  have hP : (fun y => E c < y ∧ y ≤ T ∧ c ∈ (fRun E thr0 θ R K D Lv Bt lev upd aux0 ωs φ c y).aux) =
      (fun y => E c < y ∧ y ≤ T ∧ c ∈ (fRun E thr0 θ R K D Lv Bt lev upd' aux0 ωs φ c y).aux) := by
    funext y
    apply propext
    have e := gRun_le_congr E thr0 θ R K D Lv Bt lev aux0 (forceS ωs c) (forceF K φ c) h y
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, by unfold fRun at h3 ⊢; rw [← e h2]; exact h3⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, by unfold fRun at h3 ⊢; rw [e h2]; exact h3⟩
  classical
  unfold retT
  exact find_congr hP

theorem remT_congr {upd upd' : ℕ → (ℕ → ℕ → Finset ι) → (ι → ℕ → ℝ) → Finset ι → (ι → ℝ) × Finset ι}
    (T : ℕ) (ωs : ι → Bool) (φ : ℕ → ℕ → ℕ → Fin K → ι → Bool) (h : ∀ a < T, upd a = upd' a) (c : ι) :
    remT E thr0 θ R K D Lv Bt lev upd aux0 T ωs φ c = remT E thr0 θ R K D Lv Bt lev upd' aux0 T ωs φ c := by
  have hP : (fun y => E c < y ∧ y ≤ T ∧ ¬ ∃ r ℓ, c ∈ (fRun E thr0 θ R K D Lv Bt lev upd aux0 ωs φ c y).pools r ℓ) =
      (fun y => E c < y ∧ y ≤ T ∧ ¬ ∃ r ℓ, c ∈ (fRun E thr0 θ R K D Lv Bt lev upd' aux0 ωs φ c y).pools r ℓ) := by
    funext y
    apply propext
    have e := gRun_le_congr E thr0 θ R K D Lv Bt lev aux0 (forceS ωs c) (forceF K φ c) h y
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, by unfold fRun at h3 ⊢; rw [← e h2]; exact h3⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, by unfold fRun at h3 ⊢; rw [e h2]; exact h3⟩
  classical
  unfold remT
  exact find_congr hP

theorem outZ_congr {upd upd' : ℕ → (ℕ → ℕ → Finset ι) → (ι → ℕ → ℝ) → Finset ι → (ι → ℝ) × Finset ι}
    (jmax T : ℕ) (ωs : ι → Bool) (φ : ℕ → ℕ → ℕ → Fin K → ι → Bool) (h : ∀ a < T, upd a = upd' a) (c : ι) :
    outZ E thr0 θ R K D Lv Bt lev upd aux0 jmax T ωs φ c = outZ E thr0 θ R K D Lv Bt lev upd' aux0 jmax T ωs φ c := by
  unfold outZ
  rw [retT_congr E thr0 θ R K D Lv Bt lev aux0 T ωs φ h c, remT_congr E thr0 θ R K D Lv Bt lev aux0 T ωs φ h c]

/-- **Mixed walk outcomes read the update rules (actual and forced) only at units `< T`.** -/
theorem outMix_congr {upd upd' : ℕ → (ℕ → ℕ → Finset ι) → (ι → ℕ → ℝ) → Finset ι → (ι → ℝ) × Finset ι}
    {U U' : ι → ℕ → (ℕ → ℕ → Finset ι) → (ι → ℕ → ℝ) → Finset ι → (ι → ℝ) × Finset ι} (A : ι → Finset ι)
    (jmax T : ℕ) (ωs : ι → Bool) (φ : ℕ → ℕ → ℕ → Fin K → ι → Bool) (h : ∀ a < T, upd a = upd' a)
    (hU : ∀ c, ∀ a < T, U c a = U' c a) (c : ι) :
    outMix E thr0 θ R K D Lv Bt lev upd aux0 U A jmax T ωs φ c =
      outMix E thr0 θ R K D Lv Bt lev upd' aux0 U' A jmax T ωs φ c := by
  unfold outMix
  rw [outA_congr E thr0 θ R K D Lv Bt lev aux0 jmax T ωs φ h c,
    outZ_congr E thr0 θ R K D Lv Bt lev (A c) jmax T ωs φ (hU c) c]

end Pool.P0270
