-- evidence: other Ev.psi_nonneg
import Pool.P0241.AlgBridge

open Finset

/-- The hypothesis `hΨ : 0 ≤ Ψ + α + Γ` of `probe_credit_actHyp` follows from any `ActHyp` (empty interval). -/
theorem Ev.psi_nonneg {ι : Type*} [LinearOrder ι] [Fintype ι] {E thr0 : ι → ℕ} {θ : ℝ} {R K D Lv : ℕ}
    {Bt : ℕ → ℕ} {lev : ℕ → ℕ → ℕ}
    {upd : ℕ → (ℕ → ℕ → Finset ι) → (ι → ℕ → ℝ) → Finset ι → (ι → ℝ) × Finset ι} {aux0 : Finset ι}
    {ωs : ι → Bool} {φ : ℕ → ℕ → ℕ → Fin K → ι → Bool} {ℓ cI : ℕ → ι → ℝ}
    {A Atrue V cB drawn bpol Bhat : ℕ → ℝ} {α Γ Ψ : ℝ} {W WD WB : ℕ → ℝ}
    (H : Pool.P0186.ActHyp E thr0 θ R K D Lv Bt lev upd aux0 ωs φ ℓ cI A Atrue V cB drawn bpol Bhat α Γ Ψ W WD WB) :
    0 ≤ Ψ + α + Γ ∧ Pool.P0241.alg_vs_base H 0 0 le_rfl = Pool.P0241.alg_vs_base H 0 0 le_rfl := by
  have h1 := H.htrue 0 0 le_rfl
  have h2 := H.hLB 0 0 le_rfl
  have h3 := H.hIXB 0 0 le_rfl
  simp at h1 h2 h3
  exact ⟨by linarith, rfl⟩
