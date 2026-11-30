import Pool.P0241.AlgBridge
import Pool.P0232.Inst

/-! Tests: the bridge composes with P0232's shifted `ActHyp` (whose `WD` is `0`). -/

open Finset Pool.P0089 Pool.P0194 Pool.P0001 Pool.P0050 Pool.P0212 Pool.P0226

namespace Pool.P0241.Tests

/-- P0226's/P0232's `WD = fun _ => 0` satisfies the bridge's `hWD`. -/
theorem hWD_zero : ∀ m : ℕ, (fun _ : ℕ => (0 : ℝ)) m ≤ 0 := fun _ => le_rfl

/-- `alg_vs_base` on an `ActHyp` with `WD = 0` gives ALG ≤ BASE + (Ψ + α + Γ) + Σ V on every interval: the chain
needs only the `ActHyp` fields. -/
example {ι : Type} [LinearOrder ι] [Fintype ι] {E thr0 : ι → ℕ} {θ : ℝ} {R K D Lv : ℕ} {Bt : ℕ → ℕ}
    {lev : ℕ → ℕ → ℕ} {upd : ℕ → (ℕ → ℕ → Finset ι) → (ι → ℕ → ℝ) → Finset ι → (ι → ℝ) × Finset ι}
    {aux0 : Finset ι} {ωs : ι → Bool} {φ : ℕ → ℕ → ℕ → Fin K → ι → Bool} {ℓ cI : ℕ → ι → ℝ}
    {A Atrue V cB drawn bpol Bhat : ℕ → ℝ} {α Γ Ψ : ℝ} {W WB : ℕ → ℝ}
    (H : Pool.P0186.ActHyp E thr0 θ R K D Lv Bt lev upd aux0 ωs φ ℓ cI A Atrue V cB drawn bpol Bhat α Γ Ψ W
      (fun _ => 0) WB) (s s' : ℕ) (hss : s ≤ s') :
    ∑ u ∈ Ico s s', Atrue u ≤ ∑ u ∈ Ico s s', bpol u + (Ψ + α + Γ) + ∑ u ∈ Ico s s', V u := by
  have := alg_vs_base H s s' hss
  simp only [add_zero] at this
  linarith

end Pool.P0241.Tests
