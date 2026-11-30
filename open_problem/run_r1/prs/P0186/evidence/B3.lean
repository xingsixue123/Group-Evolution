-- evidence: other Ev.retired_comparator_forced
import Pool.P0186.RunMix

/-!
`run_bound_mix`'s hypotheses `hL`, `hIX`, `htrue` and `hg` together force the learner's TRUE loss to be within
`α + Γ + Ψ + ΣV` of the comparator's loss `g` on EVERY interval during which a comparator copy `cstar j a` is in the
actual start pools (`PresA`), whatever its retirement status. `PresA` only asks for membership in the start pools
(see `Pool.P0186.presA_of_start`), and in P0156's retirement process a retired copy stays in the pools until a merge
removes it (only `aux` records retirement). So for a SAMPLED comparator copy that retires at `r` and is removed at a
later merge `m`, the hypotheses demand `Σ_{[s,s')} Atrue ≤ Σ g + α + Γ + Ψ + ΣV` on `[r, m)`, where the design's
ALG has dropped the copy (P0156/P0166: retired members leave ALG).
-/

open Finset

theorem Ev.retired_comparator_forced {ι : Type} [LinearOrder ι] [Fintype ι] {E thr0 : ι → ℕ} {θ : ℝ}
    {R K D Lv : ℕ} {Bt : ℕ → ℕ} {lev : ℕ → ℕ → ℕ}
    {upd : ℕ → (ℕ → ℕ → Finset ι) → (ι → ℕ → ℝ) → Finset ι → (ι → ℝ) × Finset ι} {aux0 : Finset ι}
    {T : ℕ} {ωs : ι → Bool} {φ : ℕ → ℕ → ℕ → Fin K → ι → Bool}
    (cstar : ℕ → ℕ → ι) (ℓ cI : ℕ → ι → ℝ) (g : ℕ → ℝ)
    (hg : ∀ j a u, j < D → Bt j ∣ a → a < T → ℓ u (cstar j a) = g u)
    (A Atrue V : ℕ → ℝ) {α Γ Ψ : ℝ}
    (hL : ∀ f s s', s ≤ s' → Pool.P0186.PresA E thr0 θ R K D Lv Bt lev upd aux0 ωs φ f s s' →
      ∑ u ∈ Ico s s', A u ≤ ∑ u ∈ Ico s s', cI u f + α + ∑ u ∈ Ico s s', V u)
    (hIX : ∀ f s s', s ≤ s' → Pool.P0186.PresA E thr0 θ R K D Lv Bt lev upd aux0 ωs φ f s s' →
      ∑ u ∈ Ico s s', cI u f ≤ ∑ u ∈ Ico s s', ℓ u f + Γ)
    (htrue : ∀ s s', s ≤ s' → ∑ u ∈ Ico s s', Atrue u ≤ ∑ u ∈ Ico s s', A u + Ψ)
    {j a s s' : ℕ} (hj : j < D) (hd : Bt j ∣ a) (ha : a < T) (hss : s ≤ s')
    (hP : Pool.P0186.PresA E thr0 θ R K D Lv Bt lev upd aux0 ωs φ (cstar j a) s s') :
    ∑ u ∈ Ico s s', Atrue u ≤ ∑ u ∈ Ico s s', g u + α + Γ + Ψ + ∑ u ∈ Ico s s', V u := by
  have h1 := hL _ s s' hss hP
  have h2 := hIX _ s s' hss hP
  have h3 := htrue s s' hss
  have h4 : ∑ u ∈ Ico s s', ℓ u (cstar j a) = ∑ u ∈ Ico s s', g u :=
    Finset.sum_congr rfl fun u _ => hg j a u hj hd ha
  linarith
